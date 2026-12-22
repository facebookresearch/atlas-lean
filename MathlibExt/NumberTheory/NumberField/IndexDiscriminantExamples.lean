/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.IndexDiscriminant
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Polynomial.Selmer
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# Two cubic power orders and a quintic power order

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08 (July 19, 2020), Examples 2.36 and 2.37,
  p. 38, and Example 2.39, p. 39. https://www.jmilne.org/math/CourseNotes/ANT.pdf
-/

public section

namespace NumberField

open Polynomial
open scoped IntermediateField

variable {K : Type*} [Field K] [NumberField K]

private theorem discr_and_integralClosure_of_root (α : K) (hgen : ℚ⟮α⟯ = ⊤) {f : ℤ[X]}
    (hm : f.Monic) (hirr : Irreducible f) (hr : aeval α f = 0) {d : ℤ}
    (hd : f.discr = d) (hs : Squarefree d) :
    discr K = d ∧ integralClosure ℤ K = Algebra.adjoin ℤ {α} := by
  let β : 𝓞 K := ⟨α, f, hm, hr⟩
  have hmin : minpoly ℤ β = f := by
    apply map_injective (algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ))
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K (Algebra.IsIntegral.isIntegral β)]
    exact (minpoly.eq_of_irreducible_of_monic
      (hm.irreducible_iff_irreducible_map_fraction_map.mp hirr)
      (by rw [aeval_map_algebraMap]; exact hr) (hm.map _)).symm
  have htop := adjoin_eq_top_of_squarefree_discr_minpoly β hgen (by rwa [hmin, hd])
  constructor
  · simpa [hmin, hd, htop] using (discr_minpoly_eq_index_sq_mul_discr β hgen).symm
  · let v : 𝓞 K →ₐ[ℤ] K := (integralClosure ℤ K).val
    calc integralClosure ℤ K = v.range := (Subalgebra.range_val _).symm
      _ = (⊤ : Subalgebra ℤ (𝓞 K)).map v := (Algebra.map_top v).symm
      _ = (Algebra.adjoin ℤ {β}).map v := congrArg (Subalgebra.map v) htop.symm
      _ = Algebra.adjoin ℤ {α} := v.map_adjoin_singleton β

/-- **The cubic field of discriminant $-23$.** If $K=\mathbb Q(\alpha)$ and
$\alpha^3-\alpha-1=0$, then $d_K=-23$ and $\mathcal O_K=\mathbb Z[\alpha]$.
Milne, *Algebraic Number Theory*, Example 2.36, p. 38. -/
theorem discr_and_integralClosure_of_cube_sub_self_sub_one (α : K) (hgen : ℚ⟮α⟯ = ⊤)
    (hr : α ^ 3 - α - 1 = 0) : discr K = -23 ∧ integralClosure ℤ K = Algebra.adjoin ℤ {α} := by
  apply discr_and_integralClosure_of_root α hgen (f := X ^ 3 - X - 1)
  · rw [sub_sub]; exact monic_X_pow_sub (by compute_degree!)
  · exact X_pow_sub_X_sub_one_irreducible (by decide)
  · simpa using hr
  · rw [discr_of_degree_eq_three (by compute_degree!)]
    norm_num [coeff_sub, coeff_X_pow, coeff_one, coeff_X]
  · rw [← Int.squarefree_natAbs]
    exact (show Nat.Prime 23 by decide).squarefree

/-- **The cubic field of discriminant $-31$.** If $K=\mathbb Q(\alpha)$ and
$\alpha^3+\alpha+1=0$, then $d_K=-31$ and $\mathcal O_K=\mathbb Z[\alpha]$.
Milne, *Algebraic Number Theory*, Example 2.37, p. 38. -/
theorem discr_and_integralClosure_of_cube_add_self_add_one (α : K) (hgen : ℚ⟮α⟯ = ⊤)
    (hr : α ^ 3 + α + 1 = 0) : discr K = -31 ∧ integralClosure ℤ K = Algebra.adjoin ℤ {α} := by
  have hm : (X ^ 3 + X + 1 : ℤ[X]).Monic := by
    rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)
  apply discr_and_integralClosure_of_root α hgen hm
  · apply hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 by compute_degree!]; decide
    · intro x
      simp only [Polynomial.IsRoot, eval_add, eval_pow, eval_X, eval_one]
      fin_cases x <;> decide
  · simpa using hr
  · rw [discr_of_degree_eq_three (by compute_degree!)]
    norm_num [coeff_add, coeff_X_pow, coeff_one, coeff_X]
  · rw [← Int.squarefree_natAbs]
    exact (show Nat.Prime 31 by decide).squarefree

private theorem discr_quintic : (X ^ 5 - X - 1 : ℤ[X]).discr = 2869 := by
  let f : ℚ[X] := X ^ 5 - X - 1
  let g : ℚ[X] := C 5 * X ^ 4 - 1
  have hf : f.natDegree = 5 := by dsimp [f]; compute_degree!
  have hg : g.natDegree = 4 := by dsimp [g]; compute_degree!
  -- Multiplication by X replaces the derivative by 4X+5 modulo f; Res(f,X) = 1.
  have he : X * g = C 4 * (X + C (5 / 4)) + f * C 5 := by
    dsimp [f, g]
    rw [mul_add, ← map_mul, show (4 : ℚ) * (5 / 4) = 5 by norm_num, C_ofNat, C_ofNat]
    ring
  have hr := resultant_mul_right f X g 5 hf.le
  rw [natDegree_X, hg, he, resultant_add_mul_right _ _ _ _ _ (by simp) hf.le,
    resultant_add_right_deg _ _ _ _ 4 (by compute_degree!), resultant_C_mul_right,
    resultant_X_add_C_right _ _ _ hf.le] at hr
  have hx : f.resultant X 5 1 = 1 := by
    have h := resultant_X_sub_C_right f 5 0 hf.le
    rw [C_0, sub_zero] at h
    norm_num [f] at h
    exact h
  have htop : f.coeff 5 = 1 := by simp [f, coeff_X_pow, coeff_X, coeff_one]
  rw [hx, one_mul, htop] at hr
  norm_num [f] at hr
  let p : ℤ[X] := X ^ 5 - X - 1
  have hp : p.natDegree = 5 := by dsimp [p]; compute_degree!
  have hm : p.Monic := by dsimp [p]; rw [sub_sub]; exact monic_X_pow_sub (by compute_degree!)
  have hd := resultant_deriv (f := p) (natDegree_pos_iff_degree_pos.mp (hp ▸ by decide))
  rw [hp, hm.leadingCoeff] at hd
  apply (Int.cast_injective (α := ℚ))
  change algebraMap ℤ ℚ p.discr = 2869
  have hr' := congrArg (algebraMap ℤ ℚ) hd
  rw [← resultant_map_map, ← derivative_map,
    show p.map (algebraMap ℤ ℚ) = f by simp [p, f]] at hr'
  have hder : f.derivative = g := by simp [f, g, C_ofNat]; ring
  rw [hder] at hr'
  norm_num [← hr] at hr' ⊢
  exact hr'.symm

/-- **The quintic field of discriminant $2869$.** If $K=\mathbb Q(\alpha)$ and
$\alpha^5-\alpha-1=0$, then $d_K=2869$ and $\mathcal O_K=\mathbb Z[\alpha]$.
Milne, *Algebraic Number Theory*, Example 2.39, p. 39. -/
theorem discr_and_integralClosure_of_pow_five_sub_self_sub_one (α : K) (hgen : ℚ⟮α⟯ = ⊤)
    (hr : α ^ 5 - α - 1 = 0) : discr K = 2869 ∧ integralClosure ℤ K = Algebra.adjoin ℤ {α} := by
  apply discr_and_integralClosure_of_root α hgen (f := X ^ 5 - X - 1)
  · rw [sub_sub]; exact monic_X_pow_sub (by compute_degree!)
  · exact X_pow_sub_X_sub_one_irreducible (by decide)
  · simpa using hr
  · exact discr_quintic
  · rw [← Int.squarefree_natAbs]
    exact (Nat.squarefree_mul (m := 19) (n := 151) (by decide)).mpr
      ⟨(show Nat.Prime 19 by decide).squarefree, (show Nat.Prime 151 by decide).squarefree⟩

end NumberField
