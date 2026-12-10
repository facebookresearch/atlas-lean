/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Ring.Int
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Analysis.Matrix.Normed

/-!
# Coefficient and multiplication norms in integral polynomial quotients

For a monic integer polynomial `f`, the power-basis coordinates in `ℤ[X]/(f)` are the
coefficients of the remainder modulo `f`. The coefficient norm of a sum is at most the sum of
its two coefficient norms. The operator norm of left multiplication is the supremum of the ratios of
output to input coefficient norms. These ratios are bounded above by the maximum absolute row sum
of the matrix of left multiplication. Both norms are zero in a degree-zero quotient.

For any natural modulus `q`, reduction of `f` gives a quotient over `ZMod q`. Lifting its reduced
coefficients by `ZMod.valMinAbs` gives a representative in the integral quotient. For `q > 0` the
coefficients lie in `(-q/2, q/2]`; at `q = 0` the coefficients are already integers.
-/

public section

open Module Polynomial

namespace AdjoinRoot

variable {f : ℤ[X]}

/-- **Coefficient supremum norm.** For monic `f : ℤ[X]`, this is the maximum absolute value of
 the coefficients of the reduced representative of `a : ℤ[X]/(f)`, or zero if `f` has degree
 zero. -/
noncomputable def coeffSupNorm (hf : f.Monic) (a : AdjoinRoot f) : ℝ :=
  ‖(powerBasis' hf).basis.equivFun a‖

/-- **Coefficient norm of a polynomial class.** For monic `f : ℤ[X]`, the coefficient norm of
 the class of `p` is the supremum norm of the vector of coefficients of `p %ₘ f` indexed by
 `Fin f.natDegree`. -/
lemma coeffSupNorm_mk (hf : f.Monic) (p : ℤ[X]) :
    coeffSupNorm hf (mk f p) = ‖fun i : Fin f.natDegree => (p %ₘ f).coeff i‖ := by
  rw [coeffSupNorm, Basis.equivFun_apply]
  congr 1

private lemma coeffSupNorm_pos (hf : f.Monic) {a : AdjoinRoot f} (ha : a ≠ 0) :
    0 < coeffSupNorm hf a := by
  rw [coeffSupNorm, norm_pos_iff]
  exact fun h => ha ((powerBasis' hf).basis.equivFun.injective (h.trans (map_zero _).symm))

/-- **Operator norm of multiplication.** For monic `f : ℤ[X]`, this is the supremum of
 `‖a * b‖∞ / ‖b‖∞` over `b : ℤ[X]/(f)`. The zero input contributes zero (`0 / 0 = 0`), so the value
 is zero when the quotient has only one element. -/
noncomputable def mulCoeffOpNorm (hf : f.Monic) (a : AdjoinRoot f) : ℝ :=
  ⨆ b : AdjoinRoot f, coeffSupNorm hf (a * b) / coeffSupNorm hf b

open scoped Matrix.Norms.Operator in
private lemma bddAbove_mulCoeffRatios (hf : f.Monic) (a : AdjoinRoot f) :
    BddAbove (Set.range fun b : AdjoinRoot f => coeffSupNorm hf (a * b) / coeffSupNorm hf b) := by
  let B := (powerBasis' hf).basis
  refine ⟨‖Algebra.leftMulMatrix B a‖, ?_⟩
  rintro _ ⟨b, rfl⟩
  by_cases hb : b = 0
  · simp [hb, coeffSupNorm]
  apply (div_le_iff₀ (coeffSupNorm_pos hf hb)).2
  simpa only [coeffSupNorm, Basis.equivFun_apply, Algebra.leftMulMatrix_mulVec_repr] using
    Matrix.linfty_opNorm_mulVec (Algebra.leftMulMatrix B a) (B.repr b)

/-- **A ratio is bounded by the multiplication norm.** For monic `f : ℤ[X]` and `a, b` in
 `ℤ[X]/(f)`, the ratio `‖a * b‖∞ / ‖b‖∞` is at most the operator norm of multiplication by `a`.
 The ratio is zero at `b = 0`. -/
lemma div_le_mulCoeffOpNorm (hf : f.Monic) (a b : AdjoinRoot f) :
    coeffSupNorm hf (a * b) / coeffSupNorm hf b ≤ mulCoeffOpNorm hf a :=
  le_ciSup (bddAbove_mulCoeffRatios hf a) b

/-- **Upper bounds on the multiplication norm.** For monic `f : ℤ[X]` and a nonnegative real
 `K`, multiplication by `a : ℤ[X]/(f)` has operator norm at most `K` exactly when
 `‖a * b‖∞ ≤ K * ‖b‖∞` for every `b` in that quotient. -/
lemma mulCoeffOpNorm_le_iff (hf : f.Monic) {a : AdjoinRoot f} {K : ℝ} (hK : 0 ≤ K) :
    mulCoeffOpNorm hf a ≤ K ↔ ∀ b, coeffSupNorm hf (a * b) ≤ K * coeffSupNorm hf b := by
  rw [mulCoeffOpNorm, ciSup_le_iff (bddAbove_mulCoeffRatios hf a)]
  apply forall_congr'
  intro b
  by_cases hb : b = 0
  · simp [hb, coeffSupNorm, hK]
  exact div_le_iff₀ (coeffSupNorm_pos hf hb)

/-- **Coefficient norm of a sum with a product.** For monic `f : ℤ[X]` and `w₁, r, w₂` in
 `ℤ[X]/(f)`, `‖w₁ + r * w₂‖∞ ≤ ‖w₁‖∞ + ‖r‖op * ‖w₂‖∞`. All arithmetic on the arguments
 takes place in the integral polynomial quotient. -/
lemma coeffSupNorm_add_mul_le (hf : f.Monic) (w₁ r w₂ : AdjoinRoot f) :
    coeffSupNorm hf (w₁ + r * w₂) ≤
      coeffSupNorm hf w₁ + mulCoeffOpNorm hf r * coeffSupNorm hf w₂ := by
  have hn : 0 ≤ mulCoeffOpNorm hf r := by
    rw [mulCoeffOpNorm]
    simpa [coeffSupNorm] using le_ciSup (bddAbove_mulCoeffRatios hf r) (0 : AdjoinRoot f)
  calc
    _ ≤ coeffSupNorm hf w₁ + coeffSupNorm hf (r * w₂) := by
      simpa only [coeffSupNorm, map_add] using
        norm_add_le ((powerBasis' hf).basis.equivFun w₁) ((powerBasis' hf).basis.equivFun (r * w₂))
    _ ≤ _ := add_le_add_right ((mulCoeffOpNorm_le_iff hf hn).1 le_rfl w₂) _

variable {q : ℕ}

/-- **Centered lift from the modular quotient.** For monic `f : ℤ[X]`, lift each coefficient of
 the remainder modulo `f.map (Int.castRingHom (ZMod q))` with `ZMod.valMinAbs`, then take its class
 in `ℤ[X]/(f)`. For `q > 0` the lifts lie in `(-q/2, q/2]` (the even-modulus tie goes to `q/2`);
 for `q = 0` each coefficient lifts to itself. -/
noncomputable def centeredLift (hf : f.Monic)
    (a : AdjoinRoot (f.map (Int.castRingHom (ZMod q)))) : AdjoinRoot f :=
  mk f ((modByMonicHom (hf.map _) a).sum fun i c => monomial i c.valMinAbs)

/-- **Centering a polynomial class.** For monic `f : ℤ[X]` and a polynomial `p` over `ZMod q`,
 its class in the quotient by the reduction of `f` lifts to the class of the sum of monomials
 obtained by centering the coefficients of the remainder of `p`. -/
lemma centeredLift_mk (hf : f.Monic) (p : (ZMod q)[X]) :
    centeredLift hf (mk (f.map (Int.castRingHom (ZMod q))) p) =
      mk f ((p %ₘ f.map (Int.castRingHom (ZMod q))).sum fun i c => monomial i c.valMinAbs) := by
  rw [centeredLift, modByMonicHom_mk]

/-- **Reduction of a centered lift.** For monic `f : ℤ[X]` and any natural modulus `q`, reducing
 the centered lift of `a` modulo `q` recovers `a` in the quotient by the reduction of `f`. -/
lemma map_centeredLift (hf : f.Monic) (a : AdjoinRoot (f.map (Int.castRingHom (ZMod q)))) :
    map (Int.castRingHom (ZMod q)) f _ dvd_rfl (centeredLift hf a) = a := by
  let p := modByMonicHom (hf.map (Int.castRingHom (ZMod q))) a
  have hpoly : (p.sum fun i c => monomial i c.valMinAbs).map (Int.castRingHom (ZMod q)) = p := by
    rw [Polynomial.sum_def, Polynomial.map_sum]
    simp_rw [Polynomial.map_monomial, Int.coe_castRingHom, ZMod.coe_valMinAbs]
    rw [← Polynomial.sum_def, Polynomial.sum_monomial_eq]
  rw [centeredLift, map, lift_mk, ← Polynomial.eval₂_map, ← algebraMap_eq,
    ← Polynomial.aeval_def, aeval_eq, hpoly]
  exact mk_leftInverse (hf.map (Int.castRingHom (ZMod q))) a

end AdjoinRoot
