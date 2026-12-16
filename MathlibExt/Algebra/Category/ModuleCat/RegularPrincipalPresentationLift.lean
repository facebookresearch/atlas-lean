/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationAdditive
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
**Regular Principal Presentation Lift.**

Let $R$ be a ring and $R_R$ its regular right module. For $r\in R$, let $\lambda_r:R_R\to R_R$
be $x\mapsto rx$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

/-- **Left Multiplication scalar injective.**

Let $R$ be a ring and $R_R$ its regular right module. For $r\in R$, let $\lambda_r:R_R\to R_R$
be $x\mapsto rx$.

An equality $\lambda_r=\lambda_s$ forces $r=s$.

Source: derived here.
-/
theorem leftMultiplication_scalar_injective :
    Function.Injective (leftMultiplication.{u, v} R) := by
  intro r s h
  have he := congrArg
    (fun f : rightRegular.{u, v} R ⟶ rightRegular.{u, v} R =>
      (regularHomEquiv R (rightRegular.{u, v} R) f).down.unop) h
  change r * 1 = s * 1 at he
  simpa only [mul_one] using he

/-- **Left Multiplication exists unique.**

Let $R$ be a ring and $R_R$ its regular right module. For $r\in R$, let $\lambda_r:R_R\to R_R$
be $x\mapsto rx$.

Every right-linear $h:R_R\to R_R$ equals $\lambda_r$ for a unique $r\in R$.

Source: derived here.
-/
theorem leftMultiplication_exists_unique
    (f : rightRegular.{u, v} R ⟶ rightRegular.{u, v} R) :
    ∃! r : R, leftMultiplication.{u, v} R r = f := by
  let r := (regularHomEquiv R (rightRegular.{u, v} R) f).down.unop
  have hr : leftMultiplication.{u, v} R r = f := by
    apply (regularHomEquiv R (rightRegular.{u, v} R)).injective
    change ULift.up ((1 : Rᵐᵒᵖ) *
        MulOpposite.op ((f.hom (ULift.up (1 : Rᵐᵒᵖ))).down.unop)) =
      f.hom (ULift.up (1 : Rᵐᵒᵖ))
    simp only [one_mul, MulOpposite.op_unop, ULift.up_down]
  refine ⟨r, hr, ?_⟩
  intro s hs
  exact leftMultiplication_scalar_injective.{u, v} R (hs.trans hr.symm)

/-- **Scalar presentation lift of a quotient morphism.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$.

Every right-linear $h:C_a\to C_b$ equals $q_{r,s}$ for some $r,s\in R$ with $sa=br$. Neither $a$
nor $b$ is assumed regular.

Source: derived here.
-/
theorem principalQuotientMap_exists (a b : R)
    (f : quotient.{u, v} R a ⟶ quotient.{u, v} R b) :
    ∃ (r s : R) (h : s * a = b * r), principalQuotientMap.{u, v} R a b r s h = f := by
  letI : Projective (rightRegular.{u, v} R) := inferInstance
  let sigma : rightRegular.{u, v} R ⟶ rightRegular.{u, v} R :=
    Projective.factorThru (cokernel.π (leftMultiplication.{u, v} R a) ≫ f)
      (cokernel.π (leftMultiplication.{u, v} R b))
  have hsigma : sigma ≫ cokernel.π (leftMultiplication.{u, v} R b) =
      cokernel.π (leftMultiplication.{u, v} R a) ≫ f :=
    Projective.factorThru_comp _ _
  have hz : (leftMultiplication.{u, v} R a ≫ sigma) ≫
      cokernel.π (leftMultiplication.{u, v} R b) = 0 := by
    rw [Category.assoc, hsigma, ← Category.assoc, cokernel.condition,
      Preadditive.zero_comp]
  let tau : rightRegular.{u, v} R ⟶ rightRegular.{u, v} R :=
    (ShortComplex.cokernelSequence_exact (leftMultiplication.{u, v} R b)).liftFromProjective
      (leftMultiplication.{u, v} R a ≫ sigma) hz
  have htau : tau ≫ leftMultiplication.{u, v} R b =
      leftMultiplication.{u, v} R a ≫ sigma :=
    (ShortComplex.cokernelSequence_exact
      (leftMultiplication.{u, v} R b)).liftFromProjective_comp _ _
  obtain ⟨r, hr, _⟩ := leftMultiplication_exists_unique.{u, v} R tau
  obtain ⟨s, hs, _⟩ := leftMultiplication_exists_unique.{u, v} R sigma
  have hm : leftMultiplication.{u, v} R r ≫ leftMultiplication.{u, v} R b =
      leftMultiplication.{u, v} R a ≫ leftMultiplication.{u, v} R s := by
    rw [hr, hs]
    exact htau
  have h : s * a = b * r :=
    (leftMultiplication_scalar_injective.{u, v} R
      (by simpa only [leftMultiplication_comp] using hm)).symm
  refine ⟨r, s, h, ?_⟩
  apply (cancel_epi (cokernel.π (leftMultiplication.{u, v} R a))).1
  rw [principalQuotientMap_π, hs]
  exact hsigma

/--
**Principal Presentation Morphism exists.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. For $x\in R$, $\lambda_x:R_R\to R_R$ is
the regular right-module map $z\mapsto xz$.

Every right-linear $h:C_a\to C_b$ lifts to a presentation morphism with degree-one map
$\lambda_r$, degree-zero map $\lambda_s$ and quotient map $h$.

Source: derived here.
-/
theorem principalPresentationMorphism_exists (a b : R)
    (f : quotient.{u, v} R a ⟶ quotient.{u, v} R b) :
    ∃ (r s : R) (h : s * a = b * r),
      (principalPresentationMorphism.{u, v} R a b r s h).τ₃ = f := by
  obtain ⟨r, s, h, hf⟩ := principalQuotientMap_exists.{u, v} R a b f
  exact ⟨r, s, h, hf⟩

end ModuleCat.RegularElement
