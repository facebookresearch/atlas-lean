/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.MaxSAT.Basic
public import Mathlib.Basic.NNReal.Basic
public import MathlibExt.Combinatorics.Optimization.MaxCutRelaxation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# The Goemans–Williamson relaxation of MAX-2SAT

For each literal, its polarity determines whether its truth sign agrees with the sign of its
variable relative to a common reference. Unary and binary clauses give nonnegative linear
combinations of signed pair terms. The relaxation replaces the products by inner products of
unit vectors in dimension `n + 1`, including a unit vector for the reference.

## References

M. X. Goemans and D. P. Williamson, "Improved approximation algorithms for maximum cut and
satisfiability problems using semidefinite programming", *J. ACM* 42(6) (1995), §7.2.1,
pp. 1133–1135, programs (Q′), (SAT) and (P′).
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.MaxSAT.GoemansWilliamson

open Finset
open scoped NNReal

/-- A weighted 2-CNF formula over `n` variables. Distinct indices may carry the same clause;
each such occurrence has its own nonnegative weight. Within a clause only distinct literals
are counted, as in Goemans–Williamson §7.2. -/
structure Instance (n : ℕ) (ι : Type*) where
  /-- The finite set of literals in each clause. -/
  clause : ι → Finset (Lit n)
  /-- A 2-CNF clause has at most two literals. -/
  card_le_two : ∀ i, (clause i).card ≤ 2
  /-- Nonnegative weight of each clause occurrence. -/
  weight : ι → ℝ≥0

/-- The real sign for a positive or negative literal, respectively. -/
noncomputable def polarity (b : Bool) : ℝ := if b then 1 else -1

/-- The clause term of (P′) in Gram coordinates, with `none` the reference. A unary clause
uses `(1 + sᵢY₀ᵢ)/2`. A binary clause uses the two reference terms and the opposite-sign pair
term, each divided by four. The ordered double sum counts the two literal orders with half
weight each, which equals one pair term on a symmetric matrix. The empty sum is zero. Only
clauses of cardinality at most two are used by an `Instance`. -/
noncomputable def clauseScore {n : ℕ} (Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    (C : Finset (Lit n)) : ℝ :=
  if C.card = 1 then
    ∑ l ∈ C, (1 + polarity l.2 * Y none (some l.1)) / 2
  else
    (∑ l ∈ C, (1 + polarity l.2 * Y none (some l.1)) / 4) +
      ∑ l ∈ C, ∑ k ∈ C, if l = k then 0 else
        (1 - polarity l.2 * polarity k.2 * Y (some l.1) (some k.1)) / 8

namespace Instance

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Total weight of the clauses satisfied by a Boolean assignment, with multiplicity. -/
noncomputable def satisfiedWeight (F : Instance n ι) (a : Fin n → Bool) : ℝ := by
  classical
  exact ∑ i, if MaxSAT.clauseSat a (F.clause i) then (F.weight i : ℝ) else 0

/-- SDP objective: weight the clause terms by their occurrence weights. Its feasible matrices
are `MathlibExt.Combinatorics.Optimization.GoemansWilliamson.SDPFeasible` on `Option (Fin n)`. -/
noncomputable def sdpObjective (F : Instance n ι)
    (Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) : ℝ :=
  ∑ i, (F.weight i : ℝ) * clauseScore Y (F.clause i)

/-- Objective of (P′) on a family of vectors in dimension `n + 1`. Feasibility requires unit
norm for every vector, including `v none`; the objective itself is defined even off that set. -/
noncomputable def vectorObjective (F : Instance n ι)
    (v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  F.sdpObjective (Matrix.gram ℝ v)

/-- The objective values attained by unit vector families for the relaxation. -/
noncomputable def relaxationValues (F : Instance n ι) : Set ℝ :=
  {z | ∃ v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
    (∀ i, ‖v i‖ = 1) ∧ F.vectorObjective v = z}

/-- The optimal value of the vector relaxation, defined as the supremum of its feasible
objective values. Attainment and comparison with the Boolean objective are separate results. -/
noncomputable def relaxationValue (F : Instance n ι) : ℝ := sSup F.relaxationValues

/-- An ε-optimal family is feasible, and its objective is at least the optimum minus ε. -/
def EpsilonOptimal (F : Instance n ι) (ε : ℝ)
    (v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ F.relaxationValue - ε ≤ F.vectorObjective v

private theorem polarity_mul_sign_eq {n : ℕ} (y : Option (Fin n) → ℝ) (a : Fin n → Bool)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (ha : ∀ i, a i = true ↔ y (some i) = y none) (l : Lit n) :
    polarity l.2 * (y none * y (some l.1)) = if a l.1 = l.2 then 1 else -1 := by
  have hprod : y none * y (some l.1) = if a l.1 = true then 1 else -1 := by
    have hiff := ha l.1
    by_cases ht : a l.1 = true
    · rw [ite_eq_left ht]
      have heq : y (some l.1) = y none := hiff.mp ht
      rw [heq]
      rcases hy none with h0 | h0 <;> rw [h0] <;> norm_num
    · rw [ite_eq_right ht]
      have hne : y (some l.1) ≠ y none := mt hiff.mpr ht
      rcases hy none with h0 | h0 <;> rcases hy (some l.1) with h1 | h1
      · exact absurd (h1.trans h0.symm) hne
      · rw [h0, h1]; norm_num
      · rw [h0, h1]; norm_num
      · exact absurd (h1.trans h0.symm) hne
  rw [hprod]
  cases a l.1 <;> cases l.2 <;> simp [polarity]

private theorem clauseScore_sign_eq {n : ℕ} (y : Option (Fin n) → ℝ) (a : Fin n → Bool)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (ha : ∀ i, a i = true ↔ y (some i) = y none)
    (C : Finset (Lit n)) (hC : C.card ≤ 2) :
    clauseScore (fun i j => y i * y j) C = if MaxSAT.clauseSat a C then 1 else 0 := by
  classical
  have hy0sq : y none * y none = 1 := by
    rcases hy none with h0 | h0 <;> rw [h0] <;> norm_num
  have hpair (l k : Lit n) :
      polarity l.2 * polarity k.2 * (y (some l.1) * y (some k.1)) =
        (polarity l.2 * (y none * y (some l.1))) * (polarity k.2 * (y none * y (some k.1))) := by
    calc polarity l.2 * polarity k.2 * (y (some l.1) * y (some k.1))
        = polarity l.2 * polarity k.2 * ((y none * y none) * (y (some l.1) * y (some k.1))) := by
          rw [hy0sq, one_mul]
      _ = (polarity l.2 * (y none * y (some l.1))) *
            (polarity k.2 * (y none * y (some k.1))) := by ring
  interval_cases hcard : C.card
  · have hCe : C = ∅ := Finset.card_eq_zero.mp hcard
    subst hCe
    simp [clauseScore, MaxSAT.clauseSat]
  · obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp hcard
    have hsat : MaxSAT.clauseSat a {l} ↔ a l.1 = l.2 := by
      simp [MaxSAT.clauseSat]
    simp only [clauseScore, Finset.card_singleton, ite_true, Finset.sum_singleton, hsat,
      polarity_mul_sign_eq y a hy ha l]
    split_ifs <;> norm_num
  · obtain ⟨l, k, hlk, rfl⟩ := Finset.card_eq_two.mp hcard
    have hcard2 : ({l, k} : Finset (Lit n)).card = 2 := Finset.card_pair hlk
    have hsat : MaxSAT.clauseSat a {l, k} ↔ a l.1 = l.2 ∨ a k.1 = k.2 := by
      simp [MaxSAT.clauseSat]
    simp only [clauseScore, hcard2, show (2 : ℕ) ≠ 1 by decide, ite_false,
      Finset.sum_pair hlk, hlk, Ne.symm hlk, ite_true, hsat, hpair,
      polarity_mul_sign_eq y a hy ha]
    by_cases hl : a l.1 = l.2 <;> by_cases hk : a k.1 = k.2 <;>
      simp [hl, hk] <;> norm_num

/-- At signed rank-one matrices, the quadratic objective is the satisfied clause weight.
The Boolean assignment reads a variable as true exactly when its sign equals the reference. -/
theorem sdpObjective_sign_eq_satisfiedWeight (F : Instance n ι)
    (y : Option (Fin n) → ℝ) (a : Fin n → Bool) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (ha : ∀ i, a i = true ↔ y (some i) = y none) :
    F.sdpObjective (fun i j => y i * y j) = F.satisfiedWeight a := by
  classical
  unfold sdpObjective satisfiedWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clauseScore_sign_eq y a hy ha (F.clause i) (F.card_le_two i)]
  split_ifs <;> ring

private theorem continuous_vectorObjective (F : Instance n ι) :
    Continuous F.vectorObjective := by
  unfold vectorObjective sdpObjective
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  unfold clauseScore
  split_ifs
  · refine continuous_finsetSum _ fun l _ => ?_
    have hinner : Continuous fun v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) =>
        inner ℝ (v none) (v (some l.1)) :=
      (continuous_apply none).inner (continuous_apply (some l.1))
    simpa [Matrix.gram_apply] using (continuous_const.add (continuous_const.mul hinner)).div_const 2
  · refine (continuous_finsetSum _ fun l _ => ?_).add
      (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ => ?_)
    · have hinner : Continuous fun v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) =>
          inner ℝ (v none) (v (some l.1)) :=
        (continuous_apply none).inner (continuous_apply (some l.1))
      simpa [Matrix.gram_apply] using
        (continuous_const.add (continuous_const.mul hinner)).div_const 4
    · split_ifs
      · exact continuous_const
      · have hinner : Continuous fun v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) =>
            inner ℝ (v (some l.1)) (v (some k.1)) :=
          (continuous_apply (some l.1)).inner (continuous_apply (some k.1))
        simpa [Matrix.gram_apply] using
          (continuous_const.sub (continuous_const.mul hinner)).div_const 8

/-- The relaxation attains its optimal value over unit families in dimension `n + 1`, and
this value upper-bounds the total satisfied weight of every Boolean assignment. -/
theorem relaxationValue_isGreatest_and_upper_bound (F : Instance n ι) :
    IsGreatest F.relaxationValues F.relaxationValue ∧
      ∀ a : Fin n → Bool, F.satisfiedWeight a ≤ F.relaxationValue := by
  let S : Set (Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) :=
    Set.univ.pi fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have hS_mem : ∀ v, v ∈ S ↔ ∀ i, ‖v i‖ = 1 := by
    intro v
    simp [S]
  have hvals : F.relaxationValues = F.vectorObjective '' S := by
    ext z
    simp [relaxationValues, hS_mem]
  have hS_compact : IsCompact S :=
    isCompact_univ_pi fun _ => isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have he0_norm : ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 0
  have hS_nonempty : S.Nonempty :=
    ⟨fun _ => EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), (hS_mem _).mpr fun _ => he0_norm⟩
  obtain ⟨v₀, hv₀S, hv₀max⟩ :=
    hS_compact.exists_isMaxOn hS_nonempty (continuous_vectorObjective F).continuousOn
  have hgr_v₀ : IsGreatest F.relaxationValues (F.vectorObjective v₀) := by
    rw [hvals]
    refine ⟨⟨v₀, hv₀S, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hv₀max hv
  have hval_eq : F.relaxationValue = F.vectorObjective v₀ := hgr_v₀.csSup_eq
  have hgr : IsGreatest F.relaxationValues F.relaxationValue := hval_eq ▸ hgr_v₀
  refine ⟨hgr, fun a => ?_⟩
  let y : Option (Fin n) → ℝ := fun o => match o with
    | none => 1
    | some i => if a i then 1 else -1
  have hy : ∀ i, y i = 1 ∨ y i = -1 := by
    intro o
    cases o with
    | none => exact Or.inl rfl
    | some i => cases h : a i <;> simp [y, h]
  have ha : ∀ i, a i = true ↔ y (some i) = y none := by
    intro i
    cases h : a i
    · simp [y, h]
      norm_num
    · simp [y, h]
  let v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun o => y o • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have hv_unit : ∀ o, ‖v o‖ = 1 := by
    intro o
    rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
    rcases hy o with h | h <;> rw [h] <;> norm_num
  have hv_gram : Matrix.gram ℝ v = fun i j => y i * y j := by
    ext i j
    simp only [Matrix.gram_apply, v, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he0_norm]
    ring
  have hmem : F.satisfiedWeight a ∈ F.relaxationValues := by
    refine ⟨v, hv_unit, ?_⟩
    rw [vectorObjective, hv_gram, F.sdpObjective_sign_eq_satisfiedWeight y a hy ha]
  exact hgr.2 hmem

end Instance
end Cslib.Algorithms.SAT.MaxSAT.GoemansWilliamson
