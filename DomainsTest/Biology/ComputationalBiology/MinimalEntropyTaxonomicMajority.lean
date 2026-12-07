/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.MinimalEntropyTaxonomicMajority
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Tests for `Domains.Biology.ComputationalBiology.MinimalEntropyTaxonomicMajority`

The test taxonomy has root `r` with children `a` and `b`, and `a` has children `a₁` and `a₂`. It
is a partial order with least element `r` whose ancestor sets are chains (`node_isChain_Iic`),
a non-vacuity witness for the tree hypothesis.

* `count` counts exact matches, not subtree members (`count ![a₁, a₁, a₂] a = 0`).
* `HasAlphaMajority` holds for `(a₁, a₁, a₂)` at `α = 2/3` and fails at `α = 3/4`.
* `IsReduction` accepts ancestors and rejects descendants; `IsConsistent` rejects a tuple with a
  strict ancestor pair; `IsConsistentReduction` rejects a reduction whose result is not
  consistent, and a consistent tuple `(b, b, b)` that is not a reduction.
* `entropy` is evaluated from its definition: `log 2` on `(a₁, a₂)` and `log 3 - (2/3) log 2`
  on `(a₁, a₁, a₂)`, which is not `log 2`, so it depends on the counts and not only on the
  number of taxa that occur.
* `IsMinimalEntropyReduction` holds for a tuple that already has an `α`-majority, and fails for
  the collapse of `(a, a, b, b)` to the root at `α = 3/4`, beaten by the reduction
  `(r, r, r, b)`. It also fails for `(a₁, a₁, a₂)` itself at `α = 3/4`, which has no
  `3/4`-majority, and for `(a₂, a₂, a₁)` at `α = 2/3`, which is not a reduction of `(a₁, a₁, a₂)`.
* `deltaH` sums over the whole subtree: `δH(a; (a₁, a₁, a₂)) = -2 log 2`, while
  `δH(b; (a₁, a₁, a₂)) = 0` and, on the leaf `a₁`, `δH(a₁; (a₁, a₁, a₂)) = -2 log 2`.
* The main theorem applies to the consistent tuple `(a₁, a₂, b)` at `α = 2/3`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.MinimalEntropyTaxonomicMajority

open Finset Real Domains.Biology.ComputationalBiology.MinimalEntropyTaxonomicMajority

/-- The taxa of the test taxonomy. -/
inductive Node
  | r
  | a
  | b
  | a₁
  | a₂
  deriving DecidableEq

namespace Node

/-- The ancestor-or-self relation of the test taxonomy. -/
def anc : Node → Node → Bool
  | r, _ => true
  | a, a => true
  | a, a₁ => true
  | a, a₂ => true
  | b, b => true
  | a₁, a₁ => true
  | a₂, a₂ => true
  | _, _ => false

/-- The five taxa of the test tree form a finite type. -/
instance : Fintype Node := ⟨{r, a, b, a₁, a₂}, fun x => by cases x <;> decide⟩

/-- Every taxon is its own ancestor. -/
theorem anc_refl : ∀ x : Node, anc x x = true := by decide

/-- The ancestor relation of the test tree is transitive. -/
theorem anc_trans : ∀ x y z : Node, anc x y = true → anc y z = true → anc x z = true := by
  decide

/-- The ancestor relation of the test tree is antisymmetric. -/
theorem anc_antisymm : ∀ x y : Node, anc x y = true → anc y x = true → x = y := by decide

/-- The ancestor-or-self order of the test tree. -/
instance : PartialOrder Node where
  le x y := anc x y = true
  le_refl := anc_refl
  le_trans := anc_trans
  le_antisymm := anc_antisymm

/-- The order of the test tree is decidable. -/
instance : DecidableLE Node := fun x y => inferInstanceAs (Decidable (anc x y = true))

/-- The strict order of the test tree is decidable. -/
instance : DecidableLT Node := fun x y => inferInstanceAs (Decidable (x ≤ y ∧ ¬y ≤ x))

/-- The root `r` is the least element. -/
instance : OrderBot Node where
  bot := r
  bot_le _ := rfl

/-- The parent-child relation of the test tree is decidable. -/
instance : DecidableRel (CovBy : Node → Node → Prop) := fun x y =>
  inferInstanceAs (Decidable (x < y ∧ ∀ c, x < c → ¬c < y))

end Node

open Node

/-- In the test taxonomy the ancestors of every taxon form a chain. -/
theorem node_isChain_Iic (x : Node) : IsChain (· ≤ ·) (Set.Iic x) := by
  have key : ∀ x y z : Node, y ≤ x → z ≤ x → y ≤ z ∨ z ≤ y := by decide
  intro y hy z hz _
  exact key x y z hy hz

/-- The tuple `(a₁, a₁, a₂)`. -/
def twoOne : Fin 3 → Node := ![a₁, a₁, a₂]

/-! ### Counts and majorities -/

/-- `a₁` occurs twice in `(a₁, a₁, a₂)`. -/
example : count twoOne a₁ = 2 := by decide

/-- `count` counts exact matches: `a`, the parent of every entry, occurs zero times. -/
example : count twoOne a = 0 := by decide

/-- `(a₁, a₁, a₂)` has a `2/3`-majority. -/
example : HasAlphaMajority (2 / 3) twoOne := by
  refine ⟨a₁, ?_⟩
  have : count twoOne a₁ = 2 := by decide
  rw [this]
  norm_num

/-- `(a₁, a₁, a₂)` has no `3/4`-majority: no taxon occurs three times. -/
example : ¬ HasAlphaMajority (3 / 4) twoOne := by
  rintro ⟨z, hz⟩
  have hle : count twoOne z ≤ 2 := by cases z <;> decide
  have : (count twoOne z : ℝ) ≤ 2 := by exact_mod_cast hle
  norm_num at hz
  linarith

/-! ### Reductions and consistency -/

/-- Replacing every entry by the ancestor `a` is a reduction. -/
example : IsReduction ![a, a, a] twoOne := by unfold IsReduction; decide

/-- Replacing ancestors by descendants is not a reduction. -/
example : ¬ IsReduction twoOne ![a, a, a] := by unfold IsReduction; decide

/-- `(a₁, a₁, a₂)` is consistent. -/
example : IsConsistent twoOne := by unfold IsConsistent; decide

/-- `(a, a₁)` is not consistent: `a` is a strict ancestor of `a₁`. -/
example : ¬ IsConsistent (![a, a₁] : Fin 2 → Node) := by unfold IsConsistent; decide

/-- `(a, a, a)` is a consistent reduction of `(a₁, a₁, a₂)`. -/
example : IsConsistentReduction ![a, a, a] twoOne := by
  unfold IsConsistentReduction IsReduction IsConsistent; decide

/-- `(a, a₁, a₂)` is a reduction of `(a₁, a₁, a₂)` but not a consistent one. -/
example : IsReduction ![a, a₁, a₂] twoOne ∧ ¬ IsConsistentReduction ![a, a₁, a₂] twoOne := by
  unfold IsConsistentReduction IsReduction IsConsistent; decide

/-- `(b, b, b)` is consistent but not a reduction of `(a₁, a₁, a₂)`, so it is not a consistent
reduction of it. -/
example : ¬ IsConsistentReduction (![b, b, b] : Fin 3 → Node) twoOne := by
  unfold IsConsistentReduction IsReduction IsConsistent; decide

/-! ### Entropy -/

/-- The entropy of `(a₁, a₂)` is `log 2`, computed from the definition. -/
theorem entropy_pair : entropy (![a₁, a₂] : Fin 2 → Node) = log 2 := by
  have himg : univ.image (![a₁, a₂] : Fin 2 → Node) = {a₁, a₂} := by decide
  have h1 : (univ.filter fun k => (![a₁, a₂] : Fin 2 → Node) k = a₁).card = 1 := by decide
  have h2 : (univ.filter fun k => (![a₁, a₂] : Fin 2 → Node) k = a₂).card = 1 := by decide
  simp only [entropy, CSLibExt.Bioinformatics.TaxonomicEvaluation.empiricalEntropy,
    CSLibExt.Bioinformatics.TaxonomicEvaluation.groupFrequency, himg,
    sum_pair (show a₁ ≠ a₂ by decide), h1, h2, card_univ, Fintype.card_fin]
  push_cast
  rw [one_div, log_inv]
  ring

/-- The entropy of `(a₁, a₁, a₂)` is `log 3 - (2/3) log 2`, computed from the definition. -/
theorem entropy_twoOne : entropy twoOne = log 3 - 2 / 3 * log 2 := by
  have himg : univ.image twoOne = {a₁, a₂} := by decide
  have h1 : (univ.filter fun k => twoOne k = a₁).card = 2 := by decide
  have h2 : (univ.filter fun k => twoOne k = a₂).card = 1 := by decide
  simp only [entropy, CSLibExt.Bioinformatics.TaxonomicEvaluation.empiricalEntropy,
    CSLibExt.Bioinformatics.TaxonomicEvaluation.groupFrequency, himg,
    sum_pair (show a₁ ≠ a₂ by decide), h1, h2, card_univ, Fintype.card_fin]
  rw [log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num)]
  push_cast
  rw [log_one]
  ring

/-- The entropy depends on the counts: `(a₁, a₁, a₂)` and `(a₁, a₂)` have the same two taxa but
different entropies. -/
example : entropy twoOne ≠ entropy (![a₁, a₂] : Fin 2 → Node) := by
  rw [entropy_twoOne, entropy_pair]
  intro h
  have h3 : log 3 = 5 / 3 * log 2 := by linarith
  have h27 : log 27 < log 32 := log_lt_log (by norm_num) (by norm_num)
  rw [show (27 : ℝ) = 3 ^ 3 by norm_num, show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow,
    log_pow] at h27
  push_cast at h27
  linarith

/-! ### Minimal-entropy reductions -/

/-- A tuple with a `2/3`-majority is its own minimal-entropy reduction. -/
example : IsMinimalEntropyReduction (2 / 3) twoOne twoOne := by
  refine ⟨fun _ => le_rfl, ⟨a₁, ?_⟩, fun B _ _ => by simp⟩
  have : count twoOne a₁ = 2 := by decide
  rw [this]
  norm_num

/-- A tuple without a `3/4`-majority is not its own minimal-entropy reduction to a
`3/4`-majority. -/
example : ¬ IsMinimalEntropyReduction (3 / 4) twoOne twoOne := by
  rintro ⟨-, ⟨z, hz⟩, -⟩
  have hle : count twoOne z ≤ 2 := by cases z <;> decide
  have : (count twoOne z : ℝ) ≤ 2 := by exact_mod_cast hle
  norm_num at hz
  linarith

/-- `(a₂, a₂, a₁)` is not a reduction of `(a₁, a₁, a₂)`, so it is not a minimal-entropy reduction
of it, although it has a `2/3`-majority and the same entropy. -/
example : ¬ IsMinimalEntropyReduction (2 / 3) twoOne ![a₂, a₂, a₁] := by
  rintro ⟨h, -, -⟩
  exact absurd (h 0) (by decide)

/-- The tuple `(a, a, b, b)`. -/
def twoTwo : Fin 4 → Node := ![a, a, b, b]

/-- Collapsing `(a, a, b, b)` to the root is not a minimal-entropy reduction to a
`3/4`-majority: the reduction `(r, r, r, b)` also has a `3/4`-majority and changes the entropy
by `|(3/4) log 3 - log 2| < log 2`. -/
example : ¬ IsMinimalEntropyReduction (3 / 4) twoTwo ![r, r, r, r] := by
  rintro ⟨-, -, h⟩
  have hB : IsReduction ![r, r, r, b] twoTwo := by unfold IsReduction; decide
  have hBm : HasAlphaMajority (3 / 4) (![r, r, r, b] : Fin 4 → Node) := by
    refine ⟨r, ?_⟩
    have : count (![r, r, r, b] : Fin 4 → Node) r = 3 := by decide
    rw [this]
    norm_num
  have h1 := h _ hB hBm
  have hA : entropy twoTwo = log 2 := by
    rw [entropy_eq_log_sub_sum_log, Fin.sum_univ_four]
    have hc : ∀ k, count twoTwo (twoTwo k) = 2 := by decide
    simp only [hc]
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    ring
  have hR : entropy (![r, r, r, r] : Fin 4 → Node) = 0 := by
    rw [entropy_eq_log_sub_sum_log, Fin.sum_univ_four]
    have hc : ∀ k, count (![r, r, r, r] : Fin 4 → Node) ((![r, r, r, r] : Fin 4 → Node) k) = 4 :=
      by decide
    simp only [hc]
    push_cast
    ring
  have hRb : entropy (![r, r, r, b] : Fin 4 → Node) = 2 * log 2 - 3 / 4 * log 3 := by
    rw [entropy_eq_log_sub_sum_log, Fin.sum_univ_four]
    have h0 : count (![r, r, r, b] : Fin 4 → Node) ((![r, r, r, b] : Fin 4 → Node) 0) = 3 := by
      decide
    have h1 : count (![r, r, r, b] : Fin 4 → Node) ((![r, r, r, b] : Fin 4 → Node) 1) = 3 := by
      decide
    have h2 : count (![r, r, r, b] : Fin 4 → Node) ((![r, r, r, b] : Fin 4 → Node) 2) = 3 := by
      decide
    have h3 : count (![r, r, r, b] : Fin 4 → Node) ((![r, r, r, b] : Fin 4 → Node) 3) = 1 := by
      decide
    rw [h0, h1, h2, h3]
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    rw [log_one]
    ring
  rw [hA, hR, hRb] at h1
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have h27 : log 27 < log 256 := log_lt_log (by norm_num) (by norm_num)
  rw [show (27 : ℝ) = 3 ^ 3 by norm_num, show (256 : ℝ) = 2 ^ 8 by norm_num, log_pow,
    log_pow] at h27
  push_cast at h27
  rw [sub_zero, abs_of_pos hl2] at h1
  have : |log 2 - (2 * log 2 - 3 / 4 * log 3)| < log 2 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

/-! ### The subtree entropy term -/

/-- `δH(a; (a₁, a₁, a₂)) = -2 log 2`: the term sums over the subtree of `a`, not only over `a`. -/
example : deltaH a twoOne = -(2 * log 2) := by
  have hsub : univ.filter (fun z => a ≤ z) = {a, a₁, a₂} := by decide
  have ha : count twoOne a = 0 := by decide
  have h1 : count twoOne a₁ = 2 := by decide
  have h2 : count twoOne a₂ = 1 := by decide
  rw [deltaH, hsub, sum_insert (by decide), sum_pair (by decide), ha, h1, h2]
  simp

/-- `δH(b; (a₁, a₁, a₂)) = 0`: the subtree of `b` holds no entry. -/
example : deltaH b twoOne = 0 := by
  have hsub : univ.filter (fun z => b ≤ z) = {b} := by decide
  have hb : count twoOne b = 0 := by decide
  rw [deltaH, hsub, sum_singleton, hb]
  simp

/-- `δH(a₁; (a₁, a₁, a₂)) = -2 log 2`: the subtree of the leaf `a₁` is `{a₁}`. -/
example : deltaH a₁ twoOne = -(2 * log 2) := by
  have hsub : univ.filter (fun z => a₁ ≤ z) = {a₁} := by decide
  have h1 : count twoOne a₁ = 2 := by decide
  rw [deltaH, hsub, sum_singleton, h1]
  simp

/-! ### The main theorem -/

/-- The main theorem applies to the consistent tuple `(a₁, a₂, b)` at `α = 2/3`: it returns a
consistent reduction in which the returned taxon occurs at least twice. -/
example : ∃ (x : Node) (A'' : Fin 3 → Node),
    IsConsistentReduction A'' ![a₁, a₂, b] ∧ (2 / 3 : ℝ) * 3 ≤ count A'' x :=
  let ⟨x, A'', h, _, _, _, _, hc⟩ := exists_collapse_minimal_entropy node_isChain_Iic
    (A := ![a₁, a₂, b]) (by unfold IsConsistent; decide) (α := 2 / 3) (by norm_num)
    (by norm_num)
  ⟨x, A'', h, by exact_mod_cast hc⟩

/-- The collapse onto `a` of `(a₁, a₂, b)` is a consistent reduction with a `2/3`-majority. -/
example : IsConsistentReduction ![a, a, b] ![a₁, a₂, b] ∧
    HasAlphaMajority (2 / 3) (![a, a, b] : Fin 3 → Node) := by
  refine ⟨by unfold IsConsistentReduction IsReduction IsConsistent; decide, a, ?_⟩
  have : count (![a, a, b] : Fin 3 → Node) a = 2 := by decide
  rw [this]
  norm_num

end DomainsTest.Biology.ComputationalBiology.MinimalEntropyTaxonomicMajority
