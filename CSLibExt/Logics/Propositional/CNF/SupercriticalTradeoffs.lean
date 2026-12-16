/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth
public import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Supercritical trade-offs in proof complexity

Supercriticality compares constrained refutations with the optimal unrestricted refutations
of all unsatisfiable formulas having the same number of variables. Size-depth trade-offs
use an explicit additive allowance above minimum size; allowance zero means exact minimization.
The page specifies no particular rate for this allowance. Asymptotics concern families whose
number of distinct variables tends to infinity, uniformly over all eligible refutations.
Formula size is the sum of clause widths, counting distinct literals within each clause.

General refutations retain the existing resolution checker and certify the depth of each
line using earlier premises. Size counts each list entry once, even when later lines use it
several times as a premise. Weakening permits any added literals, as in the prerequisite;
variable counts always concern the input formula. Tree-like size instead uses
`CNF.ResolutionTree.proofSize`.

Sources: A. A. Razborov, *A new kind of tradeoffs in propositional proof complexity*,
Journal of the ACM 63 (2016); S. F. de Rezende, N. Fleming, D. Janett, J. Nordström and
S. Pang, *Truly supercritical trade-offs for resolution, cutting planes, monotone circuits,
and Weisfeiler-Leman*, STOC (2025), https://arxiv.org/abs/2411.14267.

## Implementation notes

`decisionTreeRefutation` builds the refutation by following a decision tree that queries the
variables of the formula one at a time, each once. Along a branch, the literals fixed so far form a
partial assignment, and each subtree derives a clause every literal of which that partial
assignment falsifies. At a leaf every variable is fixed, so unsatisfiability provides a clause
of the formula that the assignment falsifies. At a node querying `x`, a child whose clause does
not mention the literal of `x` that its branch falsifies is used as it is, and otherwise the two
children's clauses are resolved on `x`. The tree has depth at most the number of variables
queried, and at most `2 ^ (k + 1) - 1` nodes for `k` queried variables.

## References

* [S. F. de Rezende, N. Fleming, D. A. Janett, J. Nordström and S. Pang, *Truly Supercritical
  Trade-offs for Resolution, Cutting Planes, Monotone Circuits, and Weisfeiler–Leman*
  (§1.2, p. 2)][derezende2024supercritical]
* [A. A. Razborov, *A New Kind of Tradeoffs in Propositional Proof
  Complexity*][razborov2016tradeoffs] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Logic.SupercriticalTradeoffsWanted

open Cslib.Logic.LegacyPL
open Filter

/-- A line `(C, d)` of a depth-annotated resolution derivation from `F`, given the earlier lines:
either `C` is a clause of `F` and `d = 0`; or `C` is the resolvent on a variable `x` of the clauses
of two earlier lines, the first containing `x` and the second its negation, and `d` is one more than
the larger of their depths; or `C` contains every literal of the clause of an earlier line
(weakening) and `d` is one more than that line's depth. -/
def IsDepthAnnotatedStep (F : CNF) (earlier : List (CNFClause × ℕ))
    (line : CNFClause × ℕ) : Prop :=
  (line.1 ∈ F ∧ line.2 = 0) ∨
    (∃ x : ℕ, ∃ left ∈ earlier, ∃ right ∈ earlier,
      (x, true) ∈ left.1 ∧ (x, false) ∈ right.1 ∧
      line.1 = CNFClause.resolvent x left.1 right.1 ∧
      line.2 = max left.2 right.2 + 1) ∨
    (∃ parent ∈ earlier, (∀ literal ∈ parent.1, literal ∈ line.1) ∧
      line.2 = parent.2 + 1)

/-- A depth-annotated resolution refutation of `F`: a list of clauses with depths whose clauses form
a resolution refutation of `F` (each a clause of `F`, a resolvent of two earlier clauses or a
weakening of an earlier one, the last being the empty clause), and in which every line is a
depth-annotated step from `F` given the lines before it. -/
def IsDepthAnnotatedRefutation (F : CNF) (π : List (CNFClause × ℕ)) : Prop :=
  F.IsResolutionRefutation (π.map Prod.fst) ∧
    ∀ i (hi : i < π.length), IsDepthAnnotatedStep F (π.take i) π[i]

/-- General resolution refutations with depth certificates. -/
abbrev Refutation (F : CNF) :=
  {π : List (CNFClause × ℕ) // IsDepthAnnotatedRefutation F π}

/-- The number of lines of a general refutation. -/
def refutationSize {F : CNF} (π : Refutation F) : ℕ := π.val.length

/-- The longest inference path in a general refutation, counting inference edges. -/
def refutationDepth {F : CNF} (π : Refutation F) : ℕ :=
  (π.val.map Prod.snd).foldr max 0

/-- Formula size: the sum of the widths of its clauses. -/
def formulaSize (F : CNF) : ℕ := (F.map CNFClause.width).sum

/-- A refutation minimizes a complexity measure among all refutations of its formula. -/
def Minimizes (μ : (F : CNF) → Refutation F → ℕ) (F : CNF)
    (π : Refutation F) : Prop :=
  ∀ ρ : Refutation F, μ F π ≤ μ F ρ

/-- A supercritical trade-off between measures `μ₁` and `μ₂` of refutations at `F`: `F` is
unsatisfiable, some refutation of `F` minimizes `μ₁`, and for every refutation `π` of `F` that
minimizes `μ₁` and every unsatisfiable CNF `G` with as many distinct variables as `F`, some
refutation of `G` has smaller `μ₂` than `π`. -/
def IsSupercriticalTradeoff (μ₁ μ₂ : (F : CNF) → Refutation F → ℕ) (F : CNF) : Prop :=
  ¬ CNFSat F ∧ (∃ π : Refutation F, Minimizes μ₁ F π) ∧
    ∀ π : Refutation F, Minimizes μ₁ F π →
      ∀ G : CNF, ¬ CNFSat G → G.vars.card = F.vars.card →
        ∃ ρ : Refutation G, μ₂ G ρ < μ₂ F π

/-- Size at most the minimum refutation size plus the specified additive allowance. -/
def NearMinimumSize {F : CNF} (allowance : ℕ) (π : Refutation F) : Prop :=
  ∀ ρ : Refutation F, refutationSize π ≤ refutationSize ρ + allowance

/-- Uniformly superlinear depth of a family of CNFs `family k` relative to `baseline`, with size
allowances `allowance k`: the number of distinct variables of `family k` tends to infinity, every
`family k` has a refutation of size at most its minimum refutation size plus `allowance k`, and for
every natural number `c`, for all sufficiently large `k`, every such refutation of `family k` has
depth greater than `c * baseline (family k)`. -/
def UniformlySuperlinearDepth (family : ℕ → CNF) (allowance : ℕ → ℕ)
    (baseline : CNF → ℕ) : Prop :=
  Tendsto (fun k ↦ (family k).vars.card) atTop atTop ∧
    (∀ k, ∃ π : Refutation (family k), NearMinimumSize (allowance k) π) ∧
    ∀ c : ℕ, ∀ᶠ k in atTop, ∀ π : Refutation (family k),
      NearMinimumSize (allowance k) π → c * baseline (family k) < refutationDepth π

/-- A supercritical size-depth trade-off for a family of CNFs `family k` with size allowances
`allowance k`: uniformly superlinear depth relative to the number of distinct variables, that is,
the number of distinct variables of `family k` tends to infinity, every `family k` has a refutation
of size at most its minimum refutation size plus `allowance k`, and for every natural number `c`,
for all sufficiently large `k`, every such refutation has depth greater than `c` times the number of
distinct variables of `family k`. -/
def IsSupercriticalSizeDepthTradeoff (family : ℕ → CNF) (allowance : ℕ → ℕ) : Prop :=
  UniformlySuperlinearDepth family allowance (fun F ↦ F.vars.card)

/-- A truly supercritical size-depth trade-off for a family of CNFs `family k` with size allowances
`allowance k`: uniformly superlinear depth relative to formula size `S(F)`, the sum of the clause
widths, that is, the number of distinct variables of `family k` tends to infinity, every `family k`
has a refutation of size at most its minimum refutation size plus `allowance k`, and for every
natural number `c`, for all sufficiently large `k`, every such refutation has depth greater than
`c · S(family k)`. -/
def IsTrulySupercriticalSizeDepthTradeoff (family : ℕ → CNF)
    (allowance : ℕ → ℕ) : Prop :=
  UniformlySuperlinearDepth family allowance formulaSize

/-- The depth of a tree-like derivation: input depth zero, with each resolution or weakening
inference contributing one edge. -/
def treeDepth {F : CNF} : {C : CNFClause} → F.ResolutionTree C → ℕ
  | _, .ax _ => 0
  | _, .resolve _ left right _ _ => max (treeDepth left) (treeDepth right) + 1
  | _, .weaken parent _ => treeDepth parent + 1

-- A clause of an unsatisfiable formula that a partial assignment `ρ` falsifies, when `ρ` fixes
-- every variable of the formula. Here `ρ` is a list of literals, and a literal `l` is falsified by
-- `ρ` when `(l.1, !l.2) ∈ ρ`.
private theorem exists_falsified_clause {F : CNF} (hF : ¬ CNFSat F) {ρ : List (ℕ × Bool)}
    (hρ : ∀ v ∈ F.vars, (v, true) ∈ ρ ∨ (v, false) ∈ ρ) :
    ∃ C ∈ F, ∀ l ∈ C, (l.1, !l.2) ∈ ρ := by
  by_contra hnone
  refine hF ⟨fun v => decide ((v, true) ∈ ρ), fun C hC => ?_⟩
  have hex : ∃ l ∈ C, (l.1, !l.2) ∉ ρ := by
    by_contra hall
    exact hnone ⟨C, hC, fun l hl => by
      by_contra hnot
      exact hall ⟨l, hl, hnot⟩⟩
  obtain ⟨⟨v, b⟩, hl, hnot⟩ := hex
  have hv : v ∈ F.vars := CNF.mem_vars.mpr ⟨C, hC, b, hl⟩
  refine ⟨v, b, hl, ?_⟩
  cases b with
  | true => simpa using (hρ v hv).resolve_right hnot
  | false => simpa using hnot

-- A literal falsified by the literals `(x, b) :: ρ` other than `(x, !b)` is falsified by `ρ`.
private theorem mem_of_mem_cons_of_ne {l : ℕ × Bool} {x : ℕ} {b : Bool} {ρ : List (ℕ × Bool)}
    (h : (l.1, !l.2) ∈ (x, b) :: ρ) (hne : l ≠ (x, !b)) : (l.1, !l.2) ∈ ρ := by
  rcases List.mem_cons.mp h with h | h
  · obtain ⟨y, c⟩ := l
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hne
  · exact h

-- The size bound grows with the number of queried variables.
private theorem two_pow_sub_one_mono {k m : ℕ} (h : k ≤ m) : 2 ^ (k + 1) - 1 ≤ 2 ^ (m + 1) - 1 :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ h)) 1

-- Two subtrees within the bound for `k` queried variables and one more node fit the bound for
-- `k + 1`.
private theorem add_add_one_le {a b : ℕ} (k : ℕ) (ha : a ≤ 2 ^ (k + 1) - 1)
    (hb : b ≤ 2 ^ (k + 1) - 1) : a + b + 1 ≤ 2 ^ (k + 1 + 1) - 1 := by
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  rw [Nat.pow_succ 2 (k + 1)]
  omega

-- The decision tree querying the variables `rest`, below a branch whose fixed literals are `ρ`:
-- a tree-like derivation of a clause that `ρ` falsifies, of depth at most the length of `rest`
-- and with at most `2 ^ (rest.length + 1) - 1` nodes.
private def refuteBelow (F : CNF) (hF : ¬ CNFSat F) : (rest : List ℕ) → (ρ : List (ℕ × Bool)) →
    (∀ v ∈ F.vars, v ∈ rest ∨ (v, true) ∈ ρ ∨ (v, false) ∈ ρ) →
    Σ C : CNFClause, {t : F.ResolutionTree C // (∀ l ∈ C, (l.1, !l.2) ∈ ρ) ∧
      treeDepth t ≤ rest.length ∧ t.proofSize ≤ 2 ^ (rest.length + 1) - 1}
  | [], ρ, hcov =>
    match hfind : F.find? (fun C => decide (∀ l ∈ C, (l.1, !l.2) ∈ ρ)) with
    | some C => ⟨C, .ax (List.mem_of_find?_eq_some hfind), (by
        have hp := List.find?_some hfind
        exact of_decide_eq_true hp), le_rfl, le_rfl⟩
    | none => absurd (exists_falsified_clause hF fun v hv =>
        (hcov v hv).resolve_left List.not_mem_nil) (by
          rintro ⟨C, hC, hfal⟩
          exact List.find?_eq_none.mp hfind C hC (decide_eq_true hfal))
  | x :: rest, ρ, hcov =>
    let r₁ := refuteBelow F hF rest ((x, true) :: ρ) fun v hv => by
      rcases hcov v hv with h | h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Or.inl List.mem_cons_self)
        · exact Or.inl h
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h))
    let r₀ := refuteBelow F hF rest ((x, false) :: ρ) fun v hv => by
      rcases hcov v hv with h | h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact Or.inl h
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h))
    if h₁ : (x, false) ∈ r₁.1 then
      if h₀ : (x, true) ∈ r₀.1 then
        ⟨CNFClause.resolvent x r₀.1 r₁.1, .resolve x r₀.2.1 r₁.2.1 h₀ h₁, by
          refine ⟨fun l hl => ?_, ?_, ?_⟩
          · rcases CNFClause.mem_resolvent.mp hl with ⟨hl, hne⟩ | ⟨hl, hne⟩
            · exact mem_of_mem_cons_of_ne (r₀.2.2.1 l hl) hne
            · exact mem_of_mem_cons_of_ne (r₁.2.2.1 l hl) hne
          · exact Nat.succ_le_succ (Nat.max_le.mpr ⟨r₀.2.2.2.1, r₁.2.2.2.1⟩)
          · exact add_add_one_le rest.length r₀.2.2.2.2 r₁.2.2.2.2⟩
      else
        ⟨r₀.1, r₀.2.1, fun l hl => mem_of_mem_cons_of_ne (r₀.2.2.1 l hl)
            fun heq => h₀ (heq ▸ hl),
          r₀.2.2.2.1.trans (Nat.le_succ _), r₀.2.2.2.2.trans (two_pow_sub_one_mono (Nat.le_succ _))⟩
    else
      ⟨r₁.1, r₁.2.1, fun l hl => mem_of_mem_cons_of_ne (r₁.2.2.1 l hl)
          fun heq => h₁ (heq ▸ hl),
        r₁.2.2.2.1.trans (Nat.le_succ _), r₁.2.2.2.2.trans (two_pow_sub_one_mono (Nat.le_succ _))⟩

-- The variables of a formula, each listed once.
private def varList (F : CNF) : List ℕ := (F.flatMap fun C => C.map Prod.fst).dedup

private theorem mem_varList {F : CNF} {v : ℕ} (hv : v ∈ F.vars) : v ∈ varList F := by
  obtain ⟨C, hC, b, hb⟩ := CNF.mem_vars.mp hv
  exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨C, hC, List.mem_map.mpr ⟨(v, b), hb, rfl⟩⟩)

private theorem length_varList_le (F : CNF) : (varList F).length ≤ F.vars.card := by
  rw [varList, ← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  refine Finset.card_le_card fun w hw => ?_
  obtain ⟨C, hC, hw⟩ := List.mem_flatMap.mp (List.mem_dedup.mp (List.mem_toFinset.mp hw))
  obtain ⟨⟨v, b⟩, hl, rfl⟩ := List.mem_map.mp hw
  exact CNF.mem_vars.mpr ⟨C, hC, b, hl⟩

-- A derivation of a clause equal to the empty clause, read as a refutation of the same depth and
-- size.
private def castNil {F : CNF} : (C : CNFClause) → C = [] → (t : F.ResolutionTree C) →
    {u : F.ResolutionTree [] // treeDepth u = treeDepth t ∧ u.proofSize = t.proofSize}
  | _, rfl, t => ⟨t, rfl, rfl⟩

/-- The decision-tree benchmark underlying supercritical trade-offs: every unsatisfiable CNF
on `n` distinct variables has a tree-like resolution refutation of depth at most `n` and size
at most `2^(n+1) - 1`, hence strictly less than `2^(n+1)`. These are existential bounds.
The definitions above state supercriticality, its size-depth specialization, and the truly
supercritical refinement using the fixed formula-size convention.

Sources: A. A. Razborov, *A new kind of tradeoffs in propositional proof complexity*,
Journal of the ACM 63 (2016); S. F. de Rezende, N. Fleming, D. Janett, J. Nordström and
S. Pang, *Truly supercritical trade-offs for resolution, cutting planes, monotone circuits,
and Weisfeiler-Leman*, STOC (2025), https://arxiv.org/abs/2411.14267. -/
@[no_expose] def decisionTreeRefutation (F : CNF) (hF : ¬ CNFSat F) :
  {t : F.ResolutionTree [] //
    treeDepth t ≤ F.vars.card ∧ t.proofSize ≤ 2 ^ (F.vars.card + 1) - 1} :=
  let r := refuteBelow F hF (varList F) [] fun v hv => Or.inl (mem_varList hv)
  let u := castNil r.1 (List.eq_nil_iff_forall_not_mem.mpr fun l hl => by
    simpa using r.2.2.1 l hl) r.2.1
  ⟨u.1, by
    rw [u.2.1, u.2.2]
    exact ⟨r.2.2.2.1.trans (length_varList_le F),
      r.2.2.2.2.trans (two_pow_sub_one_mono (length_varList_le F))⟩⟩

end MathlibExt.Logic.SupercriticalTradeoffsWanted
