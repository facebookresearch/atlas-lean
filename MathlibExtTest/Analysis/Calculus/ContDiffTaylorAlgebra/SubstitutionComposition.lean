/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import all MathlibExt.Analysis.Calculus.ContDiffTaylorAlgebra.Substitution

/-! # Centered composition of smooth Taylor pullbacks

Starting at `1`, the affine map `5 + 2x` lands at `7`, where the quadratic map `7 + x²`
has linear coefficient `14`. The centered composite has coefficients `28` and `4`.
-/

open scoped ContDiff
open ContDiffTaylor MvPolynomial

noncomputable section

namespace SmoothTaylorCompositionTest

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "S" => smoothFunctions E

private def base : E := WithLp.toLp 2 (fun _ ↦ 1)
private def affine (y : E) : E := WithLp.toLp 2 (fun i ↦ 5 + 2 * y i)
private def quadratic (y : E) : E := WithLp.toLp 2 (fun i ↦ 7 + y i ^ 2)

private theorem affine_smooth : ContDiff ℝ ∞ affine := by
  apply contDiff_piLp'
  intro i
  exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)

private theorem quadratic_smooth : ContDiff ℝ ∞ quadratic := by
  apply contDiff_piLp'
  intro i
  exact contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2)

private abbrev I := idealOfVars (Fin 1) ℝ
private abbrev J (k : ℕ) := TaylorQuotient 1 k
private abbrev ε (k : ℕ) : J k := Ideal.Quotient.mk (I ^ (k + 1)) (X 0)
private def jet (k : ℕ) (a b : ℝ) : J k :=
  algebraMap ℝ (J k) a * ε k + algebraMap ℝ (J k) b * ε k ^ 2

private def precomp {g : E → E} (hg : ContDiff ℝ ∞ g) : S →ₐ[ℝ] S :=
  Subalgebra.functionPrecomp S S g
    (fun f ↦ (show ContDiff ℝ ∞ f.val from f.property).comp hg)

private theorem readVariable {g : E → E} (hg : ContDiff ℝ ∞ g) (x : E) (k : ℕ)
    (a b : ℝ) (h : ∀ y : E, g y 0 - g x 0 = a * (y 0 - x 0) + b * (y 0 - x 0) ^ 2) :
    taylorQuotientPullback hg x k (ε k) = jet k a b := by
  change smoothQuotientAlgEquiv x k (smoothQuotientPullback hg x k
    ((smoothQuotientAlgEquiv (g x) k).symm (Ideal.Quotient.mk _ (X 0)))) = _
  rw [smoothQuotientAlgEquiv_symm_mk, aeval_X, smoothQuotientPullback_mk,
    smoothQuotientAlgEquiv_mk]
  have hp : precomp hg (increment (g x) 0) =
      algebraMap ℝ S a * increment x 0 + algebraMap ℝ S b * (increment x 0) ^ 2 := by
    apply Subtype.ext
    funext y
    change (g y - g x) 0 = a * (y - x) 0 + b * (y - x) 0 ^ 2
    simpa only [PiLp.sub_apply] using h y
  change taylorAlgHom x k (precomp hg (increment (g x) 0)) = _
  rw [hp, jet, map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
    map_pow, taylorAlgHom_increment]

private theorem inner_read (k : ℕ) :
    taylorQuotientPullback affine_smooth base k (ε k) = jet k 2 0 := by
  apply readVariable
  intro y
  change (5 + 2 * y 0) - (5 + 2 * 1) = 2 * (y 0 - 1) + 0 * (y 0 - 1) ^ 2
  ring

private theorem outer_read (k : ℕ) :
    taylorQuotientPullback quadratic_smooth (affine base) k (ε k) = jet k 14 1 := by
  apply readVariable
  intro y
  change (7 + y 0 ^ 2) - (7 + (5 + 2 * 1) ^ 2) =
    14 * (y 0 - (5 + 2 * 1)) + 1 * (y 0 - (5 + 2 * 1)) ^ 2
  ring

private abbrev direct (k : ℕ) : J k :=
  taylorQuotientPullback (quadratic_smooth.comp affine_smooth) base k (ε k)

private abbrev successive (k : ℕ) : J k :=
  taylorQuotientPullback affine_smooth base k
    (taylorQuotientPullback quadratic_smooth (affine base) k (ε k))

private theorem direct_read (k : ℕ) : direct k = jet k 28 4 := by
  apply readVariable
  intro y
  change (7 + (5 + 2 * y 0) ^ 2) - (7 + (5 + 2 * 1) ^ 2) =
    28 * (y 0 - 1) + 4 * (y 0 - 1) ^ 2
  ring

private theorem successive_read (k : ℕ) : successive k = jet k 28 4 := by
  rw [successive, outer_read]
  simp only [jet, map_add, map_mul, map_pow, inner_read, map_zero, map_one,
    zero_mul, add_zero, one_mul, map_ofNat]
  ring

private def readCoeff (k d : ℕ) (hd : d ≤ k) : J k →+ ℝ :=
  QuotientAddGroup.lift (I ^ (k + 1)).toAddSubgroup
    (coeffAddMonoidHom (Finsupp.single (0 : Fin 1) d)) (by
      intro p hp
      change p.coeff (Finsupp.single (0 : Fin 1) d) = 0
      apply (mem_pow_idealOfVars_iff' (k + 1) p).mp hp
      simpa only [Finsupp.degree_single] using Nat.lt_succ_of_le hd)

private theorem readCoeff_jet (k d : ℕ) (hd : d ≤ k) (a b : ℝ) :
    readCoeff k d hd (jet k a b) = a * (if d = 1 then 1 else 0) + b * (if d = 2 then 1 else 0) := by
  let q := Ideal.Quotient.mkₐ ℝ (I ^ (k + 1))
  have h : jet k a b = q (C a * X 0 + C b * X 0 ^ 2) := by
    simp only [q, jet, map_add, map_mul, map_pow, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, Ideal.Quotient.mkₐ_eq_mk]
  rw [h]
  change (C a * X 0 + C b * X 0 ^ 2 : MvPolynomial (Fin 1) ℝ).coeff
    (Finsupp.single 0 d) = _
  simp [coeff_single_X_pow, eq_comm (a := (2 : ℕ))]

/-- Both original routes have linear coefficient `28` already in the order-one quotient. -/
example : readCoeff 1 1 (by decide) (direct 1) = 28 ∧
    readCoeff 1 1 (by decide) (successive 1) = 28 := by
  constructor
  · rw [direct_read, readCoeff_jet]; norm_num
  · rw [successive_read, readCoeff_jet]; norm_num

/-- Both order-two jets retain the linear coefficient and the nonzero quadratic coefficient. -/
example : (readCoeff 2 1 (by decide) (direct 2), readCoeff 2 2 (by decide) (direct 2)) = (28, 4) ∧
    (readCoeff 2 1 (by decide) (successive 2), readCoeff 2 2 (by decide) (successive 2)) =
      (28, 4) := by
  constructor
  · simp only [direct_read, readCoeff_jet]; norm_num
  · simp only [successive_read, readCoeff_jet]; norm_num

private theorem wrongCenter_read (k : ℕ) :
    taylorQuotientPullback quadratic_smooth base k (ε k) = jet k 2 1 := by
  apply readVariable
  intro y
  change (7 + y 0 ^ 2) - (7 + 1 ^ 2) = 2 * (y 0 - 1) + 1 * (y 0 - 1) ^ 2
  ring

private theorem swapped_read (k : ℕ) :
    taylorQuotientPullback (affine_smooth.comp quadratic_smooth) base k (ε k) = jet k 4 2 := by
  apply readVariable
  intro y
  change (5 + 2 * (7 + y 0 ^ 2)) - (5 + 2 * (7 + 1 ^ 2)) =
    4 * (y 0 - 1) + 2 * (y 0 - 1) ^ 2
  ring

/-- The outer map at the wrong center has coefficient `2`, not `14`; swapping the maps
changes the composite coefficient from `28` to `4`. -/
example :
    taylorQuotientPullback quadratic_smooth base 1 (ε 1) ≠
      taylorQuotientPullback quadratic_smooth (affine base) 1 (ε 1) ∧
    taylorQuotientPullback (affine_smooth.comp quadratic_smooth) base 1 (ε 1) ≠ direct 1 := by
  constructor
  · intro h
    have h' := congrArg (readCoeff 1 1 (by decide)) h
    rw [wrongCenter_read, outer_read, readCoeff_jet, readCoeff_jet] at h'
    norm_num at h'
  · intro h
    have h' := congrArg (readCoeff 1 1 (by decide)) h
    rw [swapped_read, direct_read, readCoeff_jet, readCoeff_jet] at h'
    norm_num at h'

end SmoothTaylorCompositionTest
