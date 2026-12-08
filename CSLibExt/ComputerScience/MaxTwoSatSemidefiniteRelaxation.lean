/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxTwoSatRelaxation
public import CSLibExt.Complexity.NPComplete.MaxTwoSatDefs
public import MathlibExt.Combinatorics.Optimization.GoemansWilliamsonConstant
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Semidefinite relaxation of weighted MAX-2SAT

For a well-formed instance, the signed-pair objective `sdpObjective` exactly encodes
`satisfiedWeight` on `±1` signs; replacing sign products by inner products of unit vectors
gives `vectorObjective`, whose supremum `relaxationValue` over unit vectors is attained and
upper-bounds `maximumSatisfiedWeight`. The main result is
`semidefinite_relaxation_isGreatest_and_upper_bound`.

Source: M. X. Goemans and D. P. Williamson, "Improved Approximation Algorithms for Maximum
Cut and Satisfiability Problems Using Semidefinite Programming", Journal of the ACM 42(6)
(1995), 1115–1145, §7.2.1, pp. 1133–1135, programs (Q′), (SAT), and (P′).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxTwoSat.Relaxation

open scoped BigOperators NNReal
open Cslib.Algorithms.SAT.MaxSAT.GoemansWilliamson (polarity)

/-- Variables use `some`; `none` is the reference. Out-of-range indices use the reference. -/
def literalIndex (n x : ℕ) : Option (Fin n) :=
  if h : x < n then some ⟨x, h⟩ else none

/-- The signed-pair clause score, with the reference indexed by `none` and `s = polarity`:
`(1 + s b * Y none x) / 2` for a unary clause `[(x, b)]`;
`(1 + s b * Y none x) / 4 + (1 + s c * Y none z) / 4 + (1 - s b * s c * Y x z) / 4` for a
binary clause `[(x, b), (z, c)]`; and `0` for an empty clause or one longer than two. -/
noncomputable def clauseScore (n : ℕ)
    (Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    (C : Cslib.Logic.LegacyPL.CNFClause) : ℝ :=
  match C with
  | [] => 0
  | [(x, b)] => (1 + polarity b * Y none (literalIndex n x)) / 2
  | [(x, b), (z, c)] =>
      (1 + polarity b * Y none (literalIndex n x)) / 4 +
      (1 + polarity c * Y none (literalIndex n z)) / 4 +
      (1 - polarity b * polarity c * Y (literalIndex n x) (literalIndex n z)) / 4
  | _ => 0

open Classical in
/-- The sum of the weights of the satisfied clause occurrences, assigning `false` outside the
instance's finite variable set. -/
noncomputable def satisfiedWeight (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0) (a : Fin F.1 → Bool) : ℝ :=
  ∑ k : Fin F.2.1.length,
    if Cslib.Logic.LegacyPL.CNFClause.Satisfies
        (fun x => if h : x < F.1 then a ⟨x, h⟩ else false) (F.2.1.get k)
    then (w k : ℝ) else 0

/-- The maximum satisfied weight over the finite, nonempty set of Boolean assignments. -/
noncomputable def maximumSatisfiedWeight (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0) : ℝ :=
  sSup (Set.range (satisfiedWeight F w))

open Classical in
/-- A variable is true precisely when its sign agrees with the reference sign. -/
noncomputable def signAssignment (F : MaxTwoSatInstance)
    (y : Option (Fin F.1) → ℝ) : Fin F.1 → Bool :=
  fun x => decide (y (some x) = y none)

/-- The sum, over clause occurrences, of each occurrence's weight times its clause score at
`Y`. -/
noncomputable def sdpObjective (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0)
    (Y : Matrix (Option (Fin F.1)) (Option (Fin F.1)) ℝ) : ℝ :=
  ∑ k : Fin F.2.1.length, (w k : ℝ) * clauseScore F.1 Y (F.2.1.get k)

/-- Replace each sign product by the inner product of vectors in dimension `F.1 + 1`. -/
noncomputable def vectorObjective (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0)
    (v : Option (Fin F.1) → EuclideanSpace ℝ (Fin (F.1 + 1))) : ℝ :=
  sdpObjective F w (Matrix.gram ℝ v)

/-- Feasible objective values for unit vectors, including a unit reference vector. -/
noncomputable def relaxationValues (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0) : Set ℝ :=
  {z | ∃ v : Option (Fin F.1) → EuclideanSpace ℝ (Fin (F.1 + 1)),
    (∀ i, ‖v i‖ = 1) ∧ vectorObjective F w v = z}

/-- The semidefinite relaxation optimum `Z_SDP`: the supremum of `relaxationValues F w`. -/
noncomputable def relaxationValue (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0) : ℝ :=
  sSup (relaxationValues F w)

open Classical in
/-- A unary clause scores `1` when its literal is satisfied and `0` otherwise, for signs in
`{−1, 1}`. -/
private theorem unary_score (b : Bool) (u v : ℝ) (hu : u = 1 ∨ u = -1)
    (hv : v = 1 ∨ v = -1) :
    (1 + polarity b * (u * v)) / 2 =
      @ite ℝ (decide (v = u) = b) (Classical.propDecidable _) 1 0 := by
  have h1n : (1 : ℝ) ≠ -1 := by norm_num
  have hn1 : (-1 : ℝ) ≠ 1 := by norm_num
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> cases b <;>
    simp only [polarity, ite_true, ite_false, Bool.false_eq_true,
      decide_eq_true_eq, decide_eq_false_iff_not, h1n, hn1] <;> norm_num

open Classical in
/-- A binary clause scores `1` when either literal is satisfied and `0` otherwise, for signs in
`{−1, 1}`. -/
private theorem binary_score (b c : Bool) (u0 ux uz : ℝ) (hu0 : u0 = 1 ∨ u0 = -1)
    (hux : ux = 1 ∨ ux = -1) (huz : uz = 1 ∨ uz = -1) :
    (1 + polarity b * (u0 * ux)) / 4 + (1 + polarity c * (u0 * uz)) / 4 +
        (1 - polarity b * polarity c * (ux * uz)) / 4
      = @ite ℝ (decide (ux = u0) = b ∨ decide (uz = u0) = c)
        (Classical.propDecidable _) 1 0 := by
  have h1n : (1 : ℝ) ≠ -1 := by norm_num
  have hn1 : (-1 : ℝ) ≠ 1 := by norm_num
  rcases hu0 with rfl | rfl <;> rcases hux with rfl | rfl <;>
    rcases huz with rfl | rfl <;> cases b <;> cases c <;>
    simp only [polarity, ite_true, ite_false, Bool.false_eq_true,
      decide_eq_true_eq, decide_eq_false_iff_not, h1n, hn1] <;> norm_num

open Classical in
/-- Each clause occurrence of a well-formed instance contributes `1` when satisfied and `0`
otherwise, for signs in `{−1, 1}`. -/
private theorem clauseScore_sign_eq (F : MaxTwoSatInstance) (hF : WellFormed F)
    (y : Option (Fin F.1) → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (C : Cslib.Logic.LegacyPL.CNFClause) (hC : C ∈ F.2.1) :
    clauseScore F.1 (fun i j => y i * y j) C
      = if Cslib.Logic.LegacyPL.CNFClause.Satisfies
          (fun x => if h : x < F.1 then signAssignment F y ⟨x, h⟩ else false) C
        then (1 : ℝ) else 0 := by
  obtain ⟨hlen, hvars⟩ := hF C hC
  cases C with
  | nil =>
      simp [clauseScore]
  | cons l rest =>
      cases l with
      | mk x b =>
          cases rest with
          | nil =>
              have hx : x < F.1 := hvars (x, b) (by simp)
              have hsat : Cslib.Logic.LegacyPL.CNFClause.Satisfies
                  (fun x => if h : x < F.1 then signAssignment F y ⟨x, h⟩ else false)
                  [(x, b)] ↔ decide (y (some ⟨x, hx⟩) = y none) = b := by
                simp [Cslib.Logic.LegacyPL.CNFClause.satisfies_def, dite_eq_left hx,
                  signAssignment]
              rw [hsat]
              simp only [clauseScore, literalIndex, dite_eq_left hx]
              exact unary_score b _ _ (hy none) (hy _)
          | cons l2 rest2 =>
              cases l2 with
              | mk z c =>
                  cases rest2 with
                  | nil =>
                      have hx : x < F.1 := hvars (x, b) (by simp)
                      have hz : z < F.1 := hvars (z, c) (by simp)
                      have hsat : Cslib.Logic.LegacyPL.CNFClause.Satisfies
                          (fun x => if h : x < F.1 then signAssignment F y ⟨x, h⟩
                            else false) [(x, b), (z, c)] ↔
                          (decide (y (some ⟨x, hx⟩) = y none) = b ∨
                            decide (y (some ⟨z, hz⟩) = y none) = c) := by
                        simp [Cslib.Logic.LegacyPL.CNFClause.satisfies_def, dite_eq_left hx,
                          dite_eq_left hz, signAssignment]
                      rw [hsat]
                      simp only [clauseScore, literalIndex, dite_eq_left hx, dite_eq_left hz]
                      exact binary_score b c _ _ _ (hy none) (hy _) (hy _)
                  | cons l3 rest3 =>
                      simp only [List.length] at hlen
                      omega

/-- The signed-pair objective equals the satisfied weight on `±1` signs. -/
private theorem sdpObjective_sign_eq (F : MaxTwoSatInstance) (hF : WellFormed F)
    (w : Fin F.2.1.length → ℝ≥0) (y : Option (Fin F.1) → ℝ)
    (hy : ∀ i, y i = 1 ∨ y i = -1) :
    sdpObjective F w (fun i j => y i * y j) =
      satisfiedWeight F w (signAssignment F y) := by
  unfold sdpObjective satisfiedWeight
  refine Finset.sum_congr rfl fun k _ => ?_
  have hclause := clauseScore_sign_eq F hF y hy (F.2.1.get k) (List.get_mem _ _)
  rw [hclause]
  by_cases hsat : Cslib.Logic.LegacyPL.CNFClause.Satisfies
    (fun x => if h : x < F.1 then signAssignment F y ⟨x, h⟩ else false) (F.2.1.get k) <;>
    simp

/-- The first standard basis vector of `EuclideanSpace ℝ (Fin (n + 1))`. -/
private noncomputable def stdUnit (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single ⟨0, Nat.zero_lt_succ n⟩ 1

private theorem norm_stdUnit (n : ℕ) : ‖stdUnit n‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 _

/-- A clause scoring `0` for every matrix contributes a constant (hence continuous) summand. -/
private theorem continuous_const_score (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0) (k : Fin F.2.1.length)
    (C : Cslib.Logic.LegacyPL.CNFClause)
    (hC : ∀ Y : Matrix (Option (Fin F.1)) (Option (Fin F.1)) ℝ,
      clauseScore F.1 Y C = 0) :
    Continuous fun v : Option (Fin F.1) → EuclideanSpace ℝ (Fin (F.1 + 1)) =>
      (w k : ℝ) * clauseScore F.1 (Matrix.gram ℝ v) C := by
  have heq : (fun v : Option (Fin F.1) → EuclideanSpace ℝ (Fin (F.1 + 1)) =>
      (w k : ℝ) * clauseScore F.1 (Matrix.gram ℝ v) C) = fun _ => 0 := by
    funext v
    rw [hC]
    exact mul_zero _
  rw [heq]
  exact continuous_const

/-- The vector objective is continuous in the vector family. -/
private theorem continuous_vectorObjective (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0) : Continuous (vectorObjective F w) := by
  unfold vectorObjective sdpObjective
  refine continuous_finsetSum Finset.univ fun k _ => ?_
  have hgen : ∀ C : Cslib.Logic.LegacyPL.CNFClause,
      Continuous fun v : Option (Fin F.1) → EuclideanSpace ℝ (Fin (F.1 + 1)) =>
        (w k : ℝ) * clauseScore F.1 (Matrix.gram ℝ v) C := by
    intro C
    cases C with
    | nil =>
        exact continuous_const_score F w k [] fun Y => by simp [clauseScore]
    | cons p rest =>
        cases p with
        | mk x b =>
            cases rest with
            | nil =>
                simp only [clauseScore, Matrix.gram_apply]
                fun_prop
            | cons q rest2 =>
                cases q with
                | mk z c =>
                    cases rest2 with
                    | nil =>
                        simp only [clauseScore, Matrix.gram_apply]
                        fun_prop
                    | cons r rest3 =>
                        exact continuous_const_score F w k ((x, b) :: (z, c) :: r :: rest3)
                          fun Y => by simp [clauseScore]
  exact hgen _

/-- Unit vector families form a compact set. -/
private theorem feasible_compact (n : ℕ) :
    IsCompact {v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) |
      ∀ i, ‖v i‖ = 1} := by
  have hsphere : IsCompact {x : EuclideanSpace ℝ (Fin (n + 1)) | ‖x‖ = 1} := by
    have heq : {x : EuclideanSpace ℝ (Fin (n + 1)) | ‖x‖ = 1} = Metric.sphere 0 1 := by
      ext x
      simp
    rw [heq]
    exact isCompact_sphere 0 1
  have heq : {v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, ‖v i‖ = 1} =
      Set.univ.pi (fun _ : Option (Fin n) => {x | ‖x‖ = 1}) := by
    ext v
    simp [Set.mem_pi]
  rw [heq]
  exact isCompact_univ_pi (fun _ => hsphere)

/-- The relaxation optimum is attained. -/
private theorem isGreatest_relaxation (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0) :
    IsGreatest (relaxationValues F w) (relaxationValue F w) := by
  have himg : relaxationValues F w = vectorObjective F w ''
      {v : Option (Fin F.1) → EuclideanSpace ℝ (Fin (F.1 + 1)) | ∀ i, ‖v i‖ = 1} := by
    ext z
    simp [relaxationValues, Set.mem_image]
  have hcompact : IsCompact (vectorObjective F w ''
      {v : Option (Fin F.1) → EuclideanSpace ℝ (Fin (F.1 + 1)) | ∀ i, ‖v i‖ = 1}) :=
    (feasible_compact F.1).image (continuous_vectorObjective F w)
  have hne : (vectorObjective F w ''
      {v : Option (Fin F.1) → EuclideanSpace ℝ (Fin (F.1 + 1)) | ∀ i, ‖v i‖ = 1}).Nonempty :=
    ⟨vectorObjective F w (fun _ => stdUnit F.1), (fun _ => stdUnit F.1),
      (fun _ => norm_stdUnit F.1), rfl⟩
  have h := IsCompact.isGreatest_sSup hcompact hne
  rw [← himg] at h
  exact h

/-- Signs encoding a Boolean assignment: the reference is `1` and each variable agrees with it
exactly when its assignment is `true`. -/
private noncomputable def signVec (F : MaxTwoSatInstance) (a : Fin F.1 → Bool) :
    Option (Fin F.1) → ℝ
  | none => 1
  | some x => if a x then 1 else -1

private theorem signVec_mem (F : MaxTwoSatInstance) (a : Fin F.1 → Bool) :
    ∀ i, signVec F a i = 1 ∨ signVec F a i = -1 := by
  intro i
  cases i with
  | none => exact Or.inl rfl
  | some x =>
      cases hax : a x <;> simp [signVec, hax]

private theorem signAssignment_signVec (F : MaxTwoSatInstance) (a : Fin F.1 → Bool) :
    signAssignment F (signVec F a) = a := by
  funext x
  have h1 : signVec F a (some x) = if a x then (1 : ℝ) else -1 := rfl
  have h2 : signVec F a none = (1 : ℝ) := rfl
  simp only [signAssignment, h1, h2]
  cases hax : a x <;> simp [decide_eq_false_iff_not]; norm_num

/-- A sign family embeds as collinear unit vectors. -/
private noncomputable def embedVec (F : MaxTwoSatInstance) (y : Option (Fin F.1) → ℝ) :
    Option (Fin F.1) → EuclideanSpace ℝ (Fin (F.1 + 1)) :=
  fun i => y i • stdUnit F.1

private theorem embedVec_unit (F : MaxTwoSatInstance) (y : Option (Fin F.1) → ℝ)
    (hy : ∀ i, y i = 1 ∨ y i = -1) : ∀ i, ‖embedVec F y i‖ = 1 := by
  intro i
  change ‖y i • stdUnit F.1‖ = 1
  rw [norm_smul, norm_stdUnit, mul_one, Real.norm_eq_abs]
  rcases hy i with h | h <;> rw [h] <;> norm_num

private theorem gram_embedVec (F : MaxTwoSatInstance) (y : Option (Fin F.1) → ℝ) :
    Matrix.gram ℝ (embedVec F y) = fun i j => y i * y j := by
  funext i j
  rw [Matrix.gram_apply]
  change inner ℝ (y i • stdUnit F.1) (y j • stdUnit F.1) = y i * y j
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_stdUnit]
  ring

/-- The semidefinite relaxation of weighted MAX-2SAT: the signed-pair objective exactly
encodes satisfied weight when signs are in `{−1, 1}` and truth means agreement with the
reference; replacing products by inner products of unit vectors in `ℝ^(n+1)` gives an
attained optimum upper-bounding the maximum satisfied weight. `EpsilonOptimal` records
unit feasibility and objective at least this optimum minus ε.

Weights are nonnegative and indexed by clause occurrence. `WellFormed F` supplies the
finite variable bounds and clause lengths at most two. Empty clauses score zero; repeated
literals and repeated clauses retain the repository's list semantics. Unary scores use
`(1 ± Y₀ᵢ)/2`; binary scores use half of each such reference term and one
`(1 ± Yᵢⱼ)/4`, so all coefficients are nonnegative. The decision threshold in `F` does
not affect this optimization objective.

Source: M. X. Goemans and D. P. Williamson, "Improved Approximation Algorithms for
Maximum Cut and Satisfiability Problems Using Semidefinite Programming", Journal of the
ACM 42(6) (1995), 1115–1145, §7.2.1, pp. 1133–1135, programs (Q′), (SAT), and (P′). -/
public theorem semidefinite_relaxation_isGreatest_and_upper_bound
    (F : MaxTwoSatInstance) (hF : WellFormed F) (w : Fin F.2.1.length → ℝ≥0) :
    (∀ (y : Option (Fin F.1) → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1),
      sdpObjective F w (fun i j => y i * y j) = satisfiedWeight F w (signAssignment F y)) ∧
    IsGreatest (relaxationValues F w) (relaxationValue F w) ∧
    maximumSatisfiedWeight F w ≤ relaxationValue F w := by
  have hB := isGreatest_relaxation F w
  refine ⟨fun y hy => sdpObjective_sign_eq F hF w y hy, hB, ?_⟩
  have hne : (Set.range (satisfiedWeight F w)).Nonempty :=
    ⟨satisfiedWeight F w (fun _ => false), (fun _ => false), rfl⟩
  unfold maximumSatisfiedWeight
  refine csSup_le hne fun b hb => ?_
  obtain ⟨a, rfl⟩ := hb
  have hy : ∀ i, signVec F a i = 1 ∨ signVec F a i = -1 := signVec_mem F a
  have hsign : signAssignment F (signVec F a) = a := signAssignment_signVec F a
  have hP1 := sdpObjective_sign_eq F hF w (signVec F a) hy
  rw [hsign] at hP1
  have hmem : satisfiedWeight F w a ∈ relaxationValues F w := by
    refine ⟨embedVec F (signVec F a), embedVec_unit F (signVec F a) hy, ?_⟩
    unfold vectorObjective
    rw [gram_embedVec]
    exact hP1
  exact hB.2 hmem

end MetaMathlibExt.Complexity.NPComplete.MaxTwoSat.Relaxation
