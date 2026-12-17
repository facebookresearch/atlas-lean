/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalProjectivePresentationMaps
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationAdditive

/-!
**Exact null-homotopy gauge of a principal two-term presentation map.**

For a ring $R$ and $sa=br$, the two-term presentation chain map has
components $\lambda_s$ in degree zero and $\lambda_r$ in degree one.
It is null-homotopic exactly when $r=ka$ and $s=bk$ for some $k\in R$.
The homotopy has its sole potentially nonzero component $\lambda_k$ from degree zero to one.

Neither scalar is assumed regular. This criterion therefore distinguishes
chain null-homotopy from zero on the principal cokernel: a target annihilator
residual $be=0$ may give zero quotient action but a non-null-homotopic degree-one map.
The homotopy equations use the original positive chain convention.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ProjectiveResolution HomologicalComplex

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

/-- **Single nonzero component of a principal null-homotopy.**

For $a,b,k\in R$, the homotopy component from the presentation of $R/aR$
to the presentation of $R/bR$ is $\lambda_k$ from degree zero to degree one,
and zero in every other bidegree. The regular right modules use the original lift height.

Source: derived here.
-/
def principalPresentationHomotopyComponent (a b k : R) :
    ∀ i j : ℕ, (presentationComplex (sequence.{u, v} R a)).X i ⟶
      (presentationComplex (sequence.{u, v} R b)).X j
  | 0, 1 => leftMultiplication.{u, v} R k
  | _, _ => 0

/-- **Explicit positive null-homotopy of the boundary parameters.**

For $a,b,k\in R$, the principal chain map with parameters $(ka,bk)$
is homotopic to zero by the sole component $H_{0,1}=\lambda_k$.
The degree-zero boundary is $bk$ and the degree-one boundary is $ka$.
No regularity or projective-resolution hypothesis is required.

Source: derived here.
-/
def principalPresentationNullHomotopy (a b k : R) :
    Homotopy
      (presentationComplexMap (principalPresentationMorphism.{u, v} R a b (k * a) (b * k)
        (principalPresentation_null_condition R a b k))) 0 where
  hom := principalPresentationHomotopyComponent R a b k
  zero i j hij := by
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => exact False.elim (hij (by rfl))
        | succ j => rfl
    | succ i => rfl
  comm i := by
    cases i with
    | zero =>
      change leftMultiplication R (b * k) =
        dNext 0 (principalPresentationHomotopyComponent R a b k) +
          prevD 0 (principalPresentationHomotopyComponent R a b k) + 0
      have hz : (presentationComplex (sequence.{u, v} R a)).d 0 0 = 0 :=
        (presentationComplex (sequence R a)).shape 0 0 (by decide)
      rw [dNext_nat, Nat.zero_sub, hz, CategoryTheory.Limits.zero_comp,
        prevD_eq (principalPresentationHomotopyComponent R a b k)
          (show (ComplexShape.down ℕ).Rel 1 0 by rfl), presentationComplex_d_zero]
      change leftMultiplication R (b * k) =
        0 + (leftMultiplication R k ≫ leftMultiplication R b) + 0
      simp only [zero_add, add_zero, leftMultiplication_comp]
    | succ i =>
      cases i with
      | zero =>
        change leftMultiplication R (k * a) =
          dNext 1 (principalPresentationHomotopyComponent R a b k) +
            prevD 1 (principalPresentationHomotopyComponent R a b k) + 0
        rw [dNext_eq (principalPresentationHomotopyComponent R a b k)
          (show (ComplexShape.down ℕ).Rel 1 0 by rfl), presentationComplex_d_zero,
          prevD_eq (principalPresentationHomotopyComponent R a b k)
            (show (ComplexShape.down ℕ).Rel 2 1 by rfl), presentationComplex_d_succ,
          CategoryTheory.Limits.comp_zero]
        change leftMultiplication R (k * a) =
          (leftMultiplication R a ≫ leftMultiplication R k) + 0 + 0
        simp only [add_zero, leftMultiplication_comp]
      | succ i =>
        change 0 = dNext (i + 2) (principalPresentationHomotopyComponent R a b k) +
          prevD (i + 2) (principalPresentationHomotopyComponent R a b k) + 0
        rw [dNext_eq (principalPresentationHomotopyComponent R a b k)
          (show (ComplexShape.down ℕ).Rel (i + 2) (i + 1) by rfl),
          prevD_eq (principalPresentationHomotopyComponent R a b k)
            (show (ComplexShape.down ℕ).Rel (i + 3) (i + 2) by rfl)]
        simp only [presentationComplex_d_succ, CategoryTheory.Limits.zero_comp,
          CategoryTheory.Limits.comp_zero, zero_add]

/-- **Degree-zero component of the explicit null-homotopy.**

For boundary parameters $(ka,bk)$, the sole potentially nonzero homotopy map
is $H_{0,1}=\lambda_k$ from the regular right module in degree zero to the regular right module in degree one.

Source: derived here.
-/
theorem principalPresentationNullHomotopy_hom_zero_one (a b k : R) :
    (principalPresentationNullHomotopy.{u, v} R a b k).hom 0 1 = leftMultiplication R k := rfl

/-- **Complete null-homotopy criterion for principal presentation parameters.**

For a ring $R$, $a,b,r,s\in R$ and $sa=br$, the original two-term principal
presentation map is null-homotopic exactly when $r=ka$ and $s=bk$ for some $k\in R$.
The result has no regularity assumption. Evaluation of an arbitrary $H_{0,1}$ at the ring unit
recovers the parameter $k$ and both equations.

Source: derived here.
-/
theorem principalPresentation_nullHomotopy_iff (a b r s : R) (h : s * a = b * r) :
    Nonempty (Homotopy (presentationComplexMap (principalPresentationMorphism.{u, v} R a b r s h)) 0) ↔
      ∃ k : R, r = k * a ∧ s = b * k := by
  constructor
  · rintro ⟨H⟩
    let k : R := ((H.hom 0 1).hom (ULift.up (1 : Rᵐᵒᵖ))).down.unop
    have hs : leftMultiplication R s = H.hom 0 1 ≫ leftMultiplication R b := by
      have hc := H.comm 0
      change leftMultiplication R s = dNext 0 H.hom + prevD 0 H.hom + 0 at hc
      have hz : (presentationComplex (sequence.{u, v} R a)).d 0 0 = 0 :=
        (presentationComplex (sequence R a)).shape 0 0 (by decide)
      simpa only [dNext_nat, Nat.zero_sub, hz, CategoryTheory.Limits.zero_comp,
        prevD_eq H.hom (show (ComplexShape.down ℕ).Rel 1 0 by rfl),
        presentationComplex_d_zero, zero_add, add_zero] using hc
    have hr : leftMultiplication R r = leftMultiplication R a ≫ H.hom 0 1 := by
      have hc := H.comm 1
      change leftMultiplication R r = dNext 1 H.hom + prevD 1 H.hom + 0 at hc
      simpa only [dNext_eq H.hom (show (ComplexShape.down ℕ).Rel 1 0 by rfl),
        prevD_eq H.hom (show (ComplexShape.down ℕ).Rel 2 1 by rfl),
        presentationComplex_d_zero, presentationComplex_d_succ,
        CategoryTheory.Limits.comp_zero, add_zero] using hc
    refine ⟨k, ?_, ?_⟩
    · have hu : (leftMultiplication.{u, v} R a).hom (ULift.up (1 : Rᵐᵒᵖ)) =
          MulOpposite.op a • (ULift.up (1 : Rᵐᵒᵖ) : rightRegular.{u, v} R) := by
        apply ULift.ext
        change (1 : Rᵐᵒᵖ) * MulOpposite.op a = MulOpposite.op a * 1
        rw [one_mul, mul_one]
      have he := ConcreteCategory.congr_hom hr (ULift.up (1 : Rᵐᵒᵖ))
      rw [ModuleCat.comp_apply, hu, (H.hom 0 1).hom.map_smul] at he
      have hv := congrArg (fun x : rightRegular.{u, v} R => x.down.unop) he
      simpa only [leftMultiplication_unop_apply, MulOpposite.unop_one, mul_one] using hv
    · have he := ConcreteCategory.congr_hom hs (ULift.up (1 : Rᵐᵒᵖ))
      have hv := congrArg (fun x : rightRegular.{u, v} R => x.down.unop) he
      simpa only [ModuleCat.comp_apply, leftMultiplication_unop_apply,
        MulOpposite.unop_one, mul_one] using hv
  · rintro ⟨k, rfl, rfl⟩
    exact ⟨principalPresentationNullHomotopy R a b k⟩

end ModuleCat.RegularElement
