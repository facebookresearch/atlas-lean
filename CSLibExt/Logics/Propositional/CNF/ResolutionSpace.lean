/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.Resolution
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Variable and total space of resolution refutations

A proof has a working memory consisting of a finite set of clauses. A command downloads
an input clause, adds a resolvent of two clauses currently present, or erases a clause.
The space of a refutation is the peak over all its configurations, including the two
endpoints. The space of refuting a formula is the minimum peak over its refutations.

The configuration rules, length, three space measures, and tree-like restriction follow
Jakob Nordström, *Pebble games, proof complexity, and time-space trade-offs*, LMCS 9(3:15),
2013, Definitions 2.1, 2.2 and 2.4, https://arxiv.org/abs/1307.3913v3.
For total space see also Ilario Bonacina, *Total space in resolution is at least width squared*,
ICALP 2016, §2, https://doi.org/10.4230/LIPIcs.ICALP.2016.56. Here erasure is a separate
command, as in Nordström. Clauses are sets of literals as in `ResProof`.
-/

@[expose] public section

namespace ResolutionSpace

/-- One disjunctive clause, with no repetition of a signed literal. -/
abbrev Clause := Finset Lit

/-- A configuration of resolution is the finite set of clauses currently in memory. -/
abbrev Configuration := Finset Clause

namespace Configuration

/-- The set of variables occurring in any current clause, irrespective of sign. -/
def vars (M : Configuration) : Finset ℕ :=
  (M.biUnion id).image Prod.fst

/-- Clause space counts the clauses currently in memory. -/
def clauseSpace (M : Configuration) : ℕ := M.card

/-- Variable space counts each variable once, irrespective of sign or clause. -/
def variableSpace (M : Configuration) : ℕ := M.vars.card

/-- Total space counts each literal once per containing clause. Opposite signs in one clause
and occurrences in different clauses are counted separately. -/
def totalSpace (M : Configuration) : ℕ := ∑ C ∈ M, C.card

/-- Configuration width is the size of its largest clause, or zero for empty memory. -/
def width (M : Configuration) : ℕ := M.sup Finset.card

/-- Counting distinct variables never exceeds the total number of literal occurrences. -/
theorem variableSpace_le_totalSpace (M : Configuration) : M.variableSpace ≤ M.totalSpace := by
  unfold variableSpace vars totalSpace
  exact Finset.card_image_le.trans Finset.card_biUnion_le

end Configuration

/-- A configuration command: download an axiom, resolve on a pivot, or erase a clause.
In `resolve x C D`, `C` supplies the positive pivot and `D` the negative pivot. -/
inductive Command where
  | download (C : Clause)
  | resolve (x : ℕ) (C D : Clause)
  | erase (C : Clause)

namespace Command

/-- Remove the chosen signed pivot from each premise and take the union of the remainders. -/
def resolvent (x : ℕ) (C D : Clause) : Clause := C.erase (x, true) ∪ D.erase (x, false)

/-- A download needs an input clause. An inference needs both premises in memory with the
indicated pivot signs. An erasure needs its clause in memory. -/
def Allowed (F : List Clause) (M : Configuration) : Command → Prop
  | .download C => C ∈ F
  | .resolve x C D => C ∈ M ∧ D ∈ M ∧ (x, true) ∈ C ∧ (x, false) ∈ D
  | .erase C => C ∈ M

instance (F : List Clause) (M : Configuration) (c : Command) : Decidable (c.Allowed F M) := by
  cases c <;> unfold Allowed <;> infer_instance

/-- Apply a command to memory. Validity is checked separately by `Allowed`. -/
def perform (M : Configuration) : Command → Configuration
  | .download C => insert C M
  | .resolve x C D => insert (resolvent x C D) M
  | .erase C => M.erase C

/-- Downloads and inferences contribute one unit of length; erasures contribute none. -/
def lengthCost : Command → ℕ
  | .download _ | .resolve _ _ _ => 1
  | .erase _ => 0

/-- The premises used by an inference. Download and erasure use no premise. -/
def premises : Command → Configuration
  | .resolve _ C D => {C, D}
  | _ => ∅

/-- Track clauses used since their last insertion. Erasing a clause resets its use status;
a redundant download or rederivation does not reset it. -/
def markUsed (U : Configuration) (c : Command) : Configuration :=
  match c with
  | .erase C => U.erase C
  | _ => U ∪ c.premises

/-- Ordinary clause satisfaction is preserved by a resolution inference. -/
theorem clauseSat_resolvent {σ : ℕ → Bool} {x : ℕ} {C D : Clause}
    (hC : clauseSat σ C) (hD : clauseSat σ D) : clauseSat σ (resolvent x C D) := by
  cases h : σ x with
  | false =>
    obtain ⟨l, hl, hs⟩ := hC
    refine ⟨l, Finset.mem_union.mpr (.inl (Finset.mem_erase.mpr ⟨?_, hl⟩)), hs⟩
    intro he
    subst l
    simp [h] at hs
  | true =>
    obtain ⟨l, hl, hs⟩ := hD
    refine ⟨l, Finset.mem_union.mpr (.inr (Finset.mem_erase.mpr ⟨?_, hl⟩)), hs⟩
    intro he
    subst l
    simp [h] at hs

private theorem perform_sound {σ : ℕ → Bool} {F : List Clause} {M : Configuration} {c : Command}
    (hF : ∀ C ∈ F, clauseSat σ C) (hM : ∀ C ∈ M, clauseSat σ C) (hc : c.Allowed F M) :
    ∀ C ∈ c.perform M, clauseSat σ C := by
  intro C hC
  cases c with
  | download A =>
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact hF _ hc
    · exact hM _ hC
  | resolve x A B =>
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact clauseSat_resolvent (hM _ hc.1) (hM _ hc.2.1)
    · exact hM _ hC
  | erase A => exact hM _ (Finset.mem_erase.mp hC).2

end Command

/-- Check a command trace from a given initial configuration and return the final configuration
if all commands are allowed. Stop at the first invalid command. -/
def run (F : List Clause) : Configuration → List Command → Option Configuration
  | M, [] => some M
  | M, c :: cs => if c.Allowed F M then run F (c.perform M) cs else none

/-- List every configuration of a command trace, beginning with the initial memory. This
function describes the memory changes independently of `run`'s validity check. -/
def configurations : Configuration → List Command → List Configuration
  | M, [] => [M]
  | M, c :: cs => M :: configurations (c.perform M) cs

/-- The use-once check, with `U` the clauses already used in their current stay in memory.
Each inference must use two distinct unused premises, since both parent slots count as uses.
Explicit erasure permits a later use after reintroduction; keeping a premise in memory does not. -/
def treeLikeFrom : Configuration → List Command → Bool
  | _, [] => true
  | U, c :: cs =>
    let distinct := match c with
      | .resolve _ C D => decide (C ≠ D)
      | _ => true
    distinct && decide (Disjoint c.premises U) && treeLikeFrom (c.markUsed U) cs

/-- A refutation runs from empty memory and ends with the empty clause in memory. -/
structure Refutation (F : List Clause) where
  /-- The sequence of downloads, inferences and erasures. -/
  steps : List Command
  /-- The final memory configuration. -/
  final : Configuration
  /-- Running the commands from empty memory succeeds with this final configuration. -/
  valid : run F ∅ steps = some final
  /-- The empty clause is present at the final configuration. -/
  empty_mem : ∅ ∈ final

namespace Refutation

variable {F : List Clause}

/-- The number of downloads and inferences, excluding erasures. -/
def length (π : Refutation F) : ℕ := (π.steps.map Command.lengthCost).sum

/-- A tree-like trace uses each clause at most once before erasing it. -/
def TreeLike (π : Refutation F) : Prop := treeLikeFrom ∅ π.steps = true

instance (π : Refutation F) : Decidable π.TreeLike := by
  unfold TreeLike
  infer_instance

/-- The peak of a configuration measure along the refutation. -/
def peak (π : Refutation F) (measure : Configuration → ℕ) : ℕ :=
  ((configurations ∅ π.steps).map measure).foldr max 0

/-- A refutation's clause space is its peak number of active clauses. -/
def clauseSpace (π : Refutation F) : ℕ := π.peak Configuration.clauseSpace

/-- A refutation's variable space is its peak number of distinct active variables. -/
def variableSpace (π : Refutation F) : ℕ := π.peak Configuration.variableSpace

/-- A refutation's total space is its peak number of active literal occurrences. -/
def totalSpace (π : Refutation F) : ℕ := π.peak Configuration.totalSpace

private theorem foldMax_mono {f g : Configuration → ℕ} (h : ∀ M, f M ≤ g M)
    (l : List Configuration) : (l.map f).foldr max 0 ≤ (l.map g).foldr max 0 := by
  induction l with
  | nil => exact le_rfl
  | cons M l ih => exact max_le_max (h M) ih

/-- Pointwise comparison of configuration measures implies the same comparison of peaks. -/
theorem peak_mono (π : Refutation F) {f g : Configuration → ℕ} (h : ∀ M, f M ≤ g M) :
    π.peak f ≤ π.peak g := foldMax_mono h (configurations ∅ π.steps)

/-- The peak number of variables is at most the peak number of literal occurrences. -/
theorem variableSpace_le_totalSpace (π : Refutation F) : π.variableSpace ≤ π.totalSpace :=
  π.peak_mono Configuration.variableSpace_le_totalSpace

private theorem run_sound {σ : ℕ → Bool} (hF : ∀ C ∈ F, clauseSat σ C) (steps : List Command)
    {M N : Configuration} (hM : ∀ C ∈ M, clauseSat σ C) (h : run F M steps = some N) :
    ∀ C ∈ N, clauseSat σ C := by
  induction steps generalizing M with
  | nil =>
    obtain rfl := Option.some.inj h
    exact hM
  | cons c cs ih =>
    by_cases hc : c.Allowed F M
    · exact ih (Command.perform_sound hF hM hc) (by simpa only [run, ite_eq_left hc] using h)
    · simp only [run, ite_eq_right hc, reduceCtorEq] at h

/-- No assignment can satisfy all the input clauses of a refutation. -/
theorem sound (π : Refutation F) (σ : ℕ → Bool) : ¬ ∀ C ∈ F, clauseSat σ C := by
  intro hF
  obtain ⟨l, hl, _⟩ := run_sound hF π.steps (by simp) π.valid ∅ π.empty_mem
  exact Finset.notMem_empty l hl

end Refutation

/-- Least peak space over all refutations, with value `⊤` when there are none. -/
noncomputable def minSpace (F : List Clause) (measure : Configuration → ℕ) : ℕ∞ :=
  ⨅ π : Refutation F, (π.peak measure : ℕ∞)

/-- Least peak space over the tree-like refutations only, with value `⊤` if none exist. -/
noncomputable def minTreeLikeSpace (F : List Clause) (measure : Configuration → ℕ) : ℕ∞ :=
  ⨅ π : {π : Refutation F // π.TreeLike}, (π.val.peak measure : ℕ∞)

/-- Least variable space needed to refute `F`. -/
noncomputable def variableSpace (F : List Clause) : ℕ∞ := minSpace F Configuration.variableSpace

/-- Least total space needed to refute `F`. -/
noncomputable def totalSpace (F : List Clause) : ℕ∞ := minSpace F Configuration.totalSpace

/-- Least variable space needed to refute `F` by a tree-like trace. -/
noncomputable def treeLikeVariableSpace (F : List Clause) : ℕ∞ :=
  minTreeLikeSpace F Configuration.variableSpace

/-- Least total space needed to refute `F` by a tree-like trace. -/
noncomputable def treeLikeTotalSpace (F : List Clause) : ℕ∞ :=
  minTreeLikeSpace F Configuration.totalSpace

/-- Minimizing over refutations preserves the inequality between variable space and total space. -/
theorem variableSpace_le_totalSpace (F : List Clause) : variableSpace F ≤ totalSpace F :=
  iInf_mono fun π => ENat.natCast_le_natCast.mpr π.variableSpace_le_totalSpace

end ResolutionSpace
