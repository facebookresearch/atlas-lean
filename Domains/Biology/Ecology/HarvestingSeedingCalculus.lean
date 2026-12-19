/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.HarvestingSeedingQVI
public import MathlibExt.Analysis.ViscositySolution.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Test functions and the local versus finite-jump distinction

The source's Appendix A.5 and A.7 use the appropriate test directions for the
sign of its maximum. The prose after Eq. (2.11) reverses those directions.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.11), Appendix A.5 and A.7.
-/

@[expose] public section

open Set Filter Topology Matrix

namespace Domains.Biology.Ecology.SingularHarvesting

/-- Shift a stock in exactly one coordinate.

Derived here to express the test-function derivatives in Eq. (2.11).

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.11). -/
noncomputable def axis {d : ℕ} (x : Stock d) (i : Species d) (t : ℝ) : Stock d :=
  x + t • Pi.single i 1

/-- The coordinate gradient of a smooth test function.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.11). -/
noncomputable def gradient {d : ℕ} (Φ : Stock d → ℝ) (x : Stock d) : Stock d :=
  fun i => deriv (fun t => Φ (axis x i t)) 0

/-- The two-coordinate derivative used in the covariance contraction.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.11) and Appendix A. -/
noncomputable def hessian {d : ℕ} (Φ : Stock d → ℝ) (x : Stock d) :
    Matrix (Species d) (Species d) ℝ := fun i j => gradient (fun y => gradient Φ y j) x i

/-- The QVI residual computed on a smooth test function.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eqs. (2.11)–(2.12). -/
noncomputable def smoothQVI {d : ℕ} (m : Model d) (Φ : Stock d → ℝ) (x : Stock d) : ℝ :=
  qviMax m x (discountedGenerator m x (Φ x) (gradient Φ x) (hessian Φ x)) (gradient Φ x)

/-- The state-constrained viscosity interpretation of Eq. (2.11).
A test touching from below in the interior has maximum at most zero. A test
from above relative to the closed orthant has maximum at least zero.

Derived here in the test-function style of `MathlibExt.Analysis.ViscositySolution`,
with a Hessian and the sign appropriate to the source's `max` expression.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Propositions A.5 and A.7.
-/
def IsViscosityQVI {d : ℕ} (m : Model d) (v : Stock d → ℝ) : Prop :=
  ContinuousOn v (orthant d) ∧
    (∀ x ∈ openOrthant d, ∀ f : Stock d → ℝ, ContDiff ℝ 2 f → f x = v x →
      IsLocalMinOn (fun y => v y - f y) (openOrthant d) x → smoothQVI m f x ≤ 0) ∧
    ∀ x ∈ orthant d, ∀ f : Stock d → ℝ, ContDiff ℝ 2 f → f x = v x →
      IsLocalMaxOn (fun y => v y - f y) (orthant d) x → 0 ≤ smoothQVI m f x

/-- The affine candidate has constant gradient and zero Hessian.

Derived here by differentiating along each coordinate line.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, proof of Proposition A.4. -/
theorem affineBarrier_derivatives {d : ℕ} (m : Model d) (M : ℝ) :
    (∀ x, gradient (affineBarrier m M) x = m.harvestPrice 0) ∧
    (∀ x, hessian (affineBarrier m M) x = 0) := by
  have hg (x : Stock d) : gradient (affineBarrier m M) x = m.harvestPrice 0 := by
    funext i
    unfold gradient
    have he : (fun t => affineBarrier m M (axis x i t)) =
        fun t => affineBarrier m M x + t * m.harvestPrice 0 i := by
      funext t
      have hsum : (∑ j, m.harvestPrice 0 j * (t * (Pi.single i 1 : Stock d) j)) =
          t * m.harvestPrice 0 i := by
        calc
          _ = ∑ j : Species d, if j = i then t * m.harvestPrice 0 i else 0 := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases h : j = i
            · subst j; simp [mul_comm]
            · simp [h]
          _ = _ := by simp
      simp only [affineBarrier, axis, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, hsum]
      ring
    rw [he]
    simp
  refine ⟨hg, fun x => ?_⟩
  ext i j
  have he : (fun y => gradient (affineBarrier m M) y j) = fun _ => m.harvestPrice 0 j :=
    funext fun y => congrFun (hg y) j
  change gradient (fun y => gradient (affineBarrier m M) y j) x i = 0
  rw [he]
  simp [gradient]

/-- For the source's affine candidate the full smooth QVI inequality holds under
its linear-drift condition and the stated intercept bound.

Derived here by inserting the actual gradient and Hessian into the local calculation.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Proposition 2.6 and proof of A.4. -/
theorem affineBarrier_smoothQVI {d : ℕ} (m : Model d) (hm : PriceAssumptions m)
    (x : Stock d) (hx : x ∈ orthant d) (C M : ℝ)
    (hC : ∀ i, m.drift x i ≤ m.discount * x i + C)
    (hM : C * (∑ i, m.harvestPrice 0 i) ≤ m.discount * M) :
    smoothQVI m (affineBarrier m M) x ≤ 0 := by
  simpa [smoothQVI, (affineBarrier_derivatives m M).1, (affineBarrier_derivatives m M).2] using
    affineBarrier_local m hm x hx C M hC hM

/-- A two-species candidate used to test the claimed mixed-jump bound (A.7).
On the orthant its slopes are `2−(1−1/(1+y))/(1+x)²` and
`1+1/((1+x)(1+y)²)`. Both lie in the corresponding price bands below.

Derived here as a counterexample to the intermediate implication, not a claim
that the unconditional value bound itself has been disproved.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Lemma A.1 and Eq. (A.7).
-/
noncomputable def mixedJumpCandidate (x : Stock 1) : ℝ :=
  2 * x 0 + x 1 + (1 + x 0)⁻¹ * (1 - (1 + x 1)⁻¹)

/-- Positive, state-dependent prices in the mixed-jump check, with no stock dynamics.

Derived here: the harvest price of the first species falls with the second stock,
and the seeding cost of the second species falls with the first stock.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Assumption 2.2 and Eq. (A.7).
-/
noncomputable def mixedJumpModel : Model 1 where
  drift _ := 0
  noise _ := 0
  harvestPrice x i := if i = 0 then 1 + (1 + x 1)⁻¹ else 1 / 2
  seedCost x i := if i = 0 then 3 else 1 + (1 + x 0)⁻¹
  discount := 1
  discount_pos := zero_lt_one
  drift_zero := rfl
  noise_zero := rfl

/-- The prices in the mixed-jump example satisfy the source's positivity,
continuity, monotonicity, and strict cross-state spread assumptions.

Derived here because `1/(1+xᵢ)` is positive, continuous, and antitone on the orthant.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Assumption 2.2(b) and Eq. (A.7). -/
theorem mixedJump_priceAssumptions : PriceAssumptions mixedJumpModel := by
  have hpos (x : Stock 1) (hx : x ∈ orthant 1) (i : Species 1) : 0 < 1 + x i :=
    add_pos_of_pos_of_nonneg one_pos (show (0 : ℝ) ≤ x i from hx i)
  have hbound (x : Stock 1) (hx : x ∈ orthant 1) (i : Species 1) : (1 + x i)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (show (0 : ℝ) ≤ x i from hx i))
  have hcont (i : Species 1) :
      ContinuousOn (fun x : Stock 1 => 1 + (1 + x i)⁻¹) (orthant 1) :=
    continuousOn_const.add ((continuousOn_const.add (continuous_apply i).continuousOn).inv₀
      fun x hx => (hpos x hx i).ne')
  have hanti (i : Species 1) : AntitoneOn (fun x : Stock 1 => 1 + (1 + x i)⁻¹) (orthant 1) := by
    intro x hx y hy hxy
    exact add_le_add_right ((inv_le_inv₀ (hpos y hy i) (hpos x hx i)).2
      (add_le_add_right (hxy i) 1)) 1
  constructor
  · intro x hx i
    fin_cases i
    · simpa [mixedJumpModel] using (add_pos one_pos (inv_pos.mpr (hpos x hx 1)))
    · norm_num [mixedJumpModel]
  · intro x hx i
    fin_cases i
    · norm_num [mixedJumpModel]
    · simpa [mixedJumpModel] using (add_pos one_pos (inv_pos.mpr (hpos x hx 0)))
  · apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · simpa [mixedJumpModel] using hcont 1
    · simpa [mixedJumpModel] using (continuousOn_const (c := (1 / 2 : ℝ)))
  · apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · simpa [mixedJumpModel] using (continuousOn_const (c := (3 : ℝ)))
    · simpa [mixedJumpModel] using hcont 0
  · intro x hx y hy hxy i
    fin_cases i
    · simpa [mixedJumpModel] using hanti 1 hx hy hxy
    · simp [mixedJumpModel]
  · intro x hx y hy hxy i
    fin_cases i
    · simp [mixedJumpModel]
    · simpa [mixedJumpModel] using hanti 0 hx hy hxy
  · intro x hx y hy i
    fin_cases i
    · simp [mixedJumpModel]
      linarith [hbound x hx 1]
    · simp [mixedJumpModel]
      linarith [inv_pos.mpr (hpos y hy 0)]

private theorem function_add (F G : ℝ → ℝ) : F + G = fun t => F t + G t :=
  funext fun t => Pi.add_apply _ _ t

private theorem mixedSlope₀ (x : Stock 1) (hx : 0 ≤ x) :
    gradient mixedJumpCandidate x 0 = 2 - (1 - (1 + x 1)⁻¹) / (1 + x 0) ^ 2 := by
  have he : (fun t => mixedJumpCandidate (axis x 0 t)) = fun t =>
      2 * (x 0 + t) + x 1 + (1 + (x 0 + t))⁻¹ * (1 - (1 + x 1)⁻¹) := by
    funext t
    simp [mixedJumpCandidate, axis]
  have hx0 : (0 : ℝ) ≤ x 0 := hx 0
  have hx₀ := (hasDerivAt_id (0 : ℝ)).const_add (x 0)
  have hi := (hx₀.const_add 1).inv (by simpa using (show 1 + x 0 ≠ 0 by linarith [hx0]))
  have h := (((hx₀.const_mul 2).add_const (x 1)).add
      (hi.mul_const (1 - (1 + x 1)⁻¹))).deriv
  unfold gradient
  rw [he]
  simpa [function_add, div_eq_mul_inv, sub_eq_add_neg, mul_comm] using h

private theorem mixedSlope₁ (x : Stock 1) (hx : 0 ≤ x) :
    gradient mixedJumpCandidate x 1 = 1 + (1 + x 0)⁻¹ / (1 + x 1) ^ 2 := by
  have he : (fun t => mixedJumpCandidate (axis x 1 t)) = fun t =>
      2 * x 0 + (x 1 + t) + (1 + x 0)⁻¹ * (1 - (1 + (x 1 + t))⁻¹) := by
    funext t
    simp [mixedJumpCandidate, axis]
  have hx1 : (0 : ℝ) ≤ x 1 := hx 1
  have hx₁ := (hasDerivAt_id (0 : ℝ)).const_add (x 1)
  have hi := (hx₁.const_add 1).inv (by simpa using (show 1 + x 1 ≠ 0 by linarith [hx1]))
  have h := ((hx₁.const_add (2 * x 0)).add
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hi).const_mul (1 + x 0)⁻¹)).deriv
  unfold gradient
  rw [he]
  simpa [function_add, div_eq_mul_inv, mul_comm] using h

/-- The mixed-jump candidate is nonnegative and satisfies the smooth local
QVI everywhere on the orthant in the zero-dynamics example.

Derived here by checking its actual coordinate derivatives. Together with
`mixedJump_gap`, this separates the local constraints from the jump obstacle.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.12) and Eq. (A.7).
-/
theorem mixedJump_local (x : Stock 1) (hx : x ∈ orthant 1) :
    0 ≤ mixedJumpCandidate x ∧ smoothQVI mixedJumpModel mixedJumpCandidate x ≤ 0 := by
  change 0 ≤ x at hx
  have hx0 : (0 : ℝ) ≤ x 0 := hx 0
  have hx1 : (0 : ℝ) ≤ x 1 := hx 1
  have hpos₀ : 0 < 1 + x 0 := by linarith [hx0]
  have hpos₁ : 0 < 1 + x 1 := by linarith [hx1]
  have hinv₁ : (1 + x 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hx1])
  have hy : 0 ≤ 1 - (1 + x 1)⁻¹ := sub_nonneg.mpr hinv₁
  have hΦ : 0 ≤ mixedJumpCandidate x := by
    unfold mixedJumpCandidate
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hx 0)) (hx 1))
      (mul_nonneg (inv_nonneg.mpr hpos₀.le) hy)
  refine ⟨hΦ, (qvi_le_zero_iff _ _ _ _).mpr ⟨?_, ?_⟩⟩
  · simpa [discountedGenerator, covariance, mixedJumpModel] using hΦ
  · intro i
    fin_cases i
    · change mixedJumpModel.harvestPrice x 0 ≤ gradient mixedJumpCandidate x 0 ∧
        gradient mixedJumpCandidate x 0 ≤ mixedJumpModel.seedCost x 0
      rw [mixedSlope₀ x hx]
      simp [mixedJumpModel]
      have hd : 1 ≤ (1 + x 0) ^ 2 := by nlinarith [hx0]
      have hb := div_le_self hy hd
      have hn := div_nonneg hy (sq_nonneg (1 + x 0))
      constructor <;> linarith
    · change mixedJumpModel.harvestPrice x 1 ≤ gradient mixedJumpCandidate x 1 ∧
        gradient mixedJumpCandidate x 1 ≤ mixedJumpModel.seedCost x 1
      rw [mixedSlope₁ x hx]
      simp [mixedJumpModel]
      have hp := inv_nonneg.mpr hpos₀.le
      have hd : 1 ≤ (1 + x 1) ^ 2 := by nlinarith [hx1]
      have hb := div_le_self hp hd
      have hn := div_nonneg hp (sq_nonneg (1 + x 1))
      constructor <;> linarith

private theorem sumTwo (f : Species 1 → ℝ) : (∑ i, f i) = f 0 + f 1 := Fin.sum_univ_two f

/-- For the test candidate, harvesting species one and seeding species two in
the same jump violates (A.7). The post-jump candidate plus the reward is `25/12`,
strictly larger than the pre-jump value `2`.

Derived here at `x=(1,0)` with harvest `(1,0)` and seed `(0,1/2)`.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (A.7).
-/
theorem mixedJump_gap : ¬ JumpDominates mixedJumpModel mixedJumpCandidate := by
  intro h
  let x : Stock 1 := fun i => if i = 0 then 1 else 0
  let z : Stock 1 := fun i => if i = 0 then 0 else 1 / 2
  have hx : 0 ≤ x := by intro i; fin_cases i <;> norm_num [x]
  have hz : 0 ≤ z := by intro i; fin_cases i <;> norm_num [z]
  have hy : x - x + z ∈ orthant 1 := by simpa [orthant] using hz
  have hh := h x hx x z hx hz hy
  simp only [jumpPayoff, sumTwo] at hh
  norm_num [mixedJumpCandidate, mixedJumpModel, x, z] at hh

end Domains.Biology.Ecology.SingularHarvesting
