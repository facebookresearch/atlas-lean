/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MvPolynomial.AxialSubstitution

/-! # Surviving monomials and the role of degree in axial substitution -/

open MvPolynomial.AxialSubstitution

noncomputable section

namespace AxialSubstitutionTest

-- At bidegree (2,4) the coefficient is 15, which survives modulo two. One degree
-- later there is no surviving bidegree. Both conclusions concern the quotient itself.
example : (coord (ZMod 2) 3 5 0 + coord (ZMod 2) 3 5 1) ^ 6 ≠ 0 ∧
    (∃! f : Source (ZMod 2) 7 →ₐ[ZMod 2] ProductRing (ZMod 2) 3 5,
      f (gen (ZMod 2) 7) = coord (ZMod 2) 3 5 0 + coord (ZMod 2) 3 5 1) := by
  constructor
  · intro h; exact (by decide : (Nat.choose 6 2 : ZMod 2) ≠ 0)
      ((sum_pow_eq_zero_iff _ _ _ _).mp h 2 4 rfl (by decide) (by decide))
  · apply (existsUnique_substitution_iff ..).mpr; intro i j hij hi hj; omega

-- The coefficient 2 survives modulo four; replacing a divisibility test by parity would
-- give the wrong answer even in the smallest square with nonzero generators.
example : ¬ ∃ f : Source (ZMod 4) 2 →ₐ[ZMod 4] ProductRing (ZMod 4) 2 2,
    f (gen (ZMod 4) 2) = coord (ZMod 4) 2 2 0 + coord (ZMod 4) 2 2 1 := by
  rintro ⟨f, hf⟩
  have h : ∃! g : Source (ZMod 4) 2 →ₐ[ZMod 4] ProductRing (ZMod 4) 2 2,
      g (gen (ZMod 4) 2) = _ := ⟨f, hf, fun g hg => AdjoinRoot.algHom_ext (hg.trans hf.symm)⟩
  exact (by decide : (Nat.choose 2 1 : ZMod 4) ≠ 0)
    ((existsUnique_substitution_iff _ _ _ _).mp h 1 1 rfl (by decide) (by decide))

private abbrev F := ZMod 2
private abbrev B := ProductRing F 2 2
private abbrev u : B := coord F 2 2 0
private abbrev v : B := coord F 2 2 1

private lemma uv_ne : u * v ≠ 0 := by
  intro h
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let m := MvPolynomial.monomial d (1 : F)
  have hm : (Ideal.Quotient.mk _ m : B) = 0 := by
    let q : MvPolynomial (Fin 2) F →+* B := Ideal.Quotient.mk _
    have he : m = MvPolynomial.X 0 * MvPolynomial.X 1 := by
      simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, m, d]
    exact (congrArg q he).trans ((map_mul q _ _).trans h)
  have hc := (mk_eq_zero_iff F m).mp hm d (by simp [d]) (by simp [d])
  simp [m, MvPolynomial.coeff_monomial] at hc

-- Without the linear-image hypothesis both restrictions can be the identity without
-- forcing t ↦ u+v. The alternative image u+v+uv defines an actual algebra map.
example : ∃ f : Source F 2 →ₐ[F] B, (∀ j, (axis F 2 (by decide) j).comp f = AlgHom.id _ _) ∧
    f (gen F 2) ≠ u + v := by
  let z := u + v + u * v
  have htwo : (2 : B) = 0 := by
    exact (map_ofNat (algebraMap F B) 2).symm.trans ((congrArg (algebraMap F B)
      (by decide : (2 : F) = 0)).trans (map_zero _))
  have hu : u ^ 2 = 0 := by
    change (Ideal.Quotient.mk _ (MvPolynomial.X 0) : B) ^ 2 = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
  have hv : v ^ 2 = 0 := by
    change (Ideal.Quotient.mk _ (MvPolynomial.X 1) : B) ^ 2 = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
  have hz : z ^ 2 = 0 := by simp [z, add_sq, mul_pow, htwo, hu, hv]
  let P := (Polynomial.X ^ 2 : Polynomial F)
  let f := AdjoinRoot.liftAlgHom P (Algebra.ofId F B) z (by simpa [P] using hz)
  have hf : f (gen F 2) = z := AdjoinRoot.liftAlgHom_root ..
  refine ⟨f, fun j => AdjoinRoot.algHom_ext ?_, ?_⟩
  · change axis F 2 (by decide) j (f (gen F 2)) = gen F 2
    rw [hf]; fin_cases j <;> simp [z, u, v]
  · rw [hf]; exact fun h => uv_ne (add_left_cancel (h.trans (add_zero _).symm))

-- In odd characteristic the obstruction uses powers of that prime, not powers of two.
-- The normalized substitution at n = 3 acts on an actual square, with middle coefficient -1.
example : ∃ f : Source (ZMod 3) 3 →ₐ[ZMod 3] ProductRing (ZMod 3) 3 3,
    (∀ j, (axis (ZMod 3) 3 (by decide) j).comp f = AlgHom.id _ _) ∧
      f (gen (ZMod 3) 3 ^ 2) = coord (ZMod 3) 3 3 0 ^ 2 -
        coord (ZMod 3) 3 3 0 * coord (ZMod 3) 3 3 1 + coord (ZMod 3) 3 3 1 ^ 2 := by
  obtain ⟨f, hlin, haxes⟩ := (exists_axis_normalized_iff 3 3 (by decide)).mpr ⟨1, by decide⟩
  have hf := (axes_iff_eq_sum (ZMod 3) (by decide : 0 < 3) _ hlin).mp (fun j =>
    DFunLike.congr_fun (haxes j) (gen (ZMod 3) 3))
  let B := ProductRing (ZMod 3) 3 3
  have hc : (2 : B) = -1 := by
    have h := congrArg (algebraMap (ZMod 3) B) (by decide : (2 : ZMod 3) = -1)
    simpa only [map_ofNat, map_neg, map_one] using h
  refine ⟨f, haxes, ?_⟩
  rw [map_pow, hf, add_sq, hc]; ring

-- The integral result includes n = 1 even though the class of t is then zero.
example : ∃! f : Source ℤ 1 →ₐ[ℤ] ProductRing ℤ 1 1,
    f (gen ℤ 1) = coord ℤ 1 1 0 + coord ℤ 1 1 1 := (integral_iff 1 (by decide)).mpr rfl

end AxialSubstitutionTest
