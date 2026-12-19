/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.BaseChange
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import MathlibExt.NumberTheory.Rat.HasseMinkowski
import Mathlib.Tactic

/-!
# Local–global membership in quadratic norm images

Writing a quadratic number field in the basis $1,θ$ gives a binary norm form.
The same norm computation holds in the completed tensor algebra, regardless of whether
the quadratic polynomial splits there. Rational Hasse–Minkowski for representations
therefore applies directly to these norm images.

## References

* Pete L. Clark, *Quadratic Forms over Global Fields*, §3.2, Theorem 17, p. 11,
  <https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf>.
-/

namespace MathlibExt.NumberTheory

open scoped TensorProduct
open QuadraticAlgebra Matrix

private lemma values {F B : Type*} [Field F] [CommRing B] [Algebra F B]
    {a b : F} (e : B ≃ₐ[F] QuadraticAlgebra F a b) (t : F) :
    (∃ x : B, Algebra.norm F x = t) ↔ ∃ x y : F, x^2+b*x*y-a*y^2=t := by
  have norm (z : QuadraticAlgebra F a b) : Algebra.norm F z = z.re^2+b*z.re*z.im-a*z.im^2 := by
    change (DistribSMul.toLinearMap F _ z).det=_
    rw [det_toLinearMap_eq_norm,norm_def]; ring
  constructor
  · rintro ⟨x,h⟩; exact ⟨(e x).re,(e x).im,
      (norm (e x)).symm.trans ((Algebra.norm_eq_of_algEquiv e x).trans h)⟩
  · rintro ⟨x,y,h⟩; refine ⟨e.symm ⟨x,y⟩,?_⟩; rw [Algebra.norm_eq_of_algEquiv e.symm,norm]; exact h

/-- **A rational quadratic norm is detected in the tensor algebra at every place.**
Let $L$ be a quadratic number field. A nonzero rational is a norm from $L$ precisely when
it is a norm from the tensor product at the real place and at each finite prime. The
tensor product is not required to be a field.

Source: Pete L. Clark, *Quadratic Forms over Global Fields*, §3.2, Theorem 17, p. 11,
<https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf>.
This is the quadratic case over the rationals. Clark refers to Milne for the cyclic theorem.
For a quadratic extension, the same section, Proposition 16, p. 10, and the paragraph before
Theorem 17, p. 11 (not read; unverified), identifies norms from $K(\sqrt{b})$ with isotropy of
$ax^2 + by^2 - z^2$. This links this case to the Hasse principle for ternary forms. -/
public theorem quadratic_tensor_norm_local_global (L : Type*) [Field L] [Algebra ℚ L]
    [Algebra.IsQuadraticExtension ℚ L] (t : ℚˣ) :
    (∃ x : L, Algebra.norm ℚ x = t) ↔
      (∃ x : ℝ ⊗[ℚ] L, Algebra.norm ℝ x = (t : ℚ)) ∧
      ∀ (p : ℕ) [Fact p.Prime], ∃ x : ℚ_[p] ⊗[ℚ] L, Algebra.norm ℚ_[p] x = (t : ℚ) := by
  obtain ⟨a,b,⟨e⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := ℚ) (A := L)
  let M : Matrix (Fin 2) (Fin 2) ℚ := !![1,b/2;b/2,-a]
  have sym : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have nonzero : M.det≠0 := by
    let z : QuadraticAlgebra ℚ a b := ⟨-b/2,1⟩
    have nz : e.symm z ≠ 0 := fun h ↦
      (by simpa [z] using congrArg QuadraticAlgebra.im (e.symm.map_eq_zero_iff.mp h) : False)
    have nzN := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr nz
    rw [Algebra.norm_eq_of_algEquiv e.symm] at nzN
    change (DistribSMul.toLinearMap ℚ _ z).det ≠ 0 at nzN
    rw [det_toLinearMap_eq_norm,norm_def] at nzN
    dsimp only [z] at nzN; rw [det_fin_two]; dsimp [M]; intro eq; apply nzN; linarith
  have coord {F : Type} [Field F] [CharZero F] :
      (∃ v : Fin 2 → F, ∑ i, ∑ j, (M i j:F)*v i*v j=(t:F)) ↔
      ∃ x y : F, x^2+(b:F)*x*y-(a:F)*y^2=(t:F) := by
    have calcM (v : Fin 2 → F) : ∑ i, ∑ j, (M i j:F)*v i*v j=v 0^2+(b:F)*v 0*v 1-(a:F)*v 1^2 := by
      simp [M,Fin.sum_univ_two]; ring
    constructor
    · rintro ⟨v,h⟩; exact ⟨v 0,v 1,(calcM v).symm.trans h⟩
    · rintro ⟨x,y,h⟩; exact ⟨![x,y],(calcM _).trans h⟩
  have loc (F : Type) [Field F] [CharZero F] :
      (∃ x : F ⊗[ℚ] L, Algebra.norm F x = (t:F)) ↔ ∃ x y : F, x^2+(b:F)*x*y-(a:F)*y^2=(t:F) := by
    let iso := (Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := F)) e).trans
      (baseChangeEquiv F a b)
    exact values iso _
  rw [values e]; convert (Rat.exists_quadratic_eq_iff_forall_local M sym nonzero t) using 1
  · simpa using (coord (F := ℚ)).symm
  · apply and_congr ((loc ℝ).trans coord.symm)
    apply forall_congr'; intro p; apply forall_congr'; intro hp
    exact (loc ℚ_[p]).trans coord.symm

end MathlibExt.NumberTheory
