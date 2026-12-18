/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.KernelObstructionCoefficientLaws

/-!
# Actual source/coefficient intertwining on the graded obstruction quotients

An original compatible diagram map intertwining two actual ring representations
gives the corresponding scalar-intertwining equation on the obstruction quotient.
The coefficient-ring homomorphism is arbitrary and may be noninvertible.
Composed original maps and composed scalar homomorphisms retain the same equation.

No scalar action or quotient-comparison outcome is a hypothesis: the actions are
the actual mapped diagram endomorphisms and the square is proved by functoriality.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.KernelObstructionDiagram

universe u v w uA uB uD

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (r : Retract X Y)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  {S T : KernelObstructionDiagram C}
  (ρ : A →+* End S) (σ : B →+* End T) (χ : A →+* B) (f : S ⟶ T)
  (hf : ∀ a : A, (ρ a).asHom ≫ f = f ≫ (σ (χ a)).asHom)

/-- **The original diagram intertwiner gives the actual quotient scalar square.**
For rings `A,B`, actual `ρ,σ,χ,f,hf`, degree `m` and `z ∈ Q_rᵐ(S)`,
\(Q(f)(a\cdot z)=\chi(a)\cdot Q(f)(z)\).
The input square is an original diagram equation, not a quotient outcome.

Source: native functor composition of the actual intertwining maps.
-/
include hf in
theorem quotientCoefficient_intertwining (m : ℕ) (a : A)
    (z : (quotientFunctor r m).obj S) :
    ((quotientFunctor r m).map f).hom (quotientCoefficient r S ρ m a z) =
      quotientCoefficient r T σ m (χ a) (((quotientFunctor r m).map f).hom z) := by
  have h := congrArg
    (fun g : S ⟶ T => (((quotientFunctor r m).map g).hom z)) (hf a)
  simpa only [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
    quotientCoefficient] using h

/-- **A genuine coefficient restriction retains the original quotient action.**
For a ring `D`, actual `κ : D → A`, original `ρ` and `z ∈ Q_rᵐ(S)`,
\((\rho\circ\kappa)(d)\cdot z=\rho(\kappa d)\cdot z\).
The restriction uses the actual composed ring homomorphism.

Source: the original representation and coefficient evaluation.
-/
theorem quotientCoefficient_restrict {D : Type uD} [Ring D] (κ : D →+* A)
    (m : ℕ) (d : D) (z : (quotientFunctor r m).obj S) :
    quotientCoefficient r S (ρ.comp κ) m d z = quotientCoefficient r S ρ m (κ d) z := rfl

/-- **Two original coefficient intertwiners compose with their actual scalar maps.**
For an additional ring `D`, actual `τ : D → End U`, `ψ : B → D`, map `g:T→U`
with its original square, the composite has scalar map \(\psi\circ\chi\).
No inverse ring map or assumed quotient semilinearity is used.

Source: the two original diagram squares and native category composition.
-/
include hf in
theorem coefficient_intertwining_comp {D : Type uD} [Ring D]
    {U : KernelObstructionDiagram C} (τ : D →+* End U) (ψ : B →+* D) (g : T ⟶ U)
    (hg : ∀ b : B, (σ b).asHom ≫ g = g ≫ (τ (ψ b)).asHom) (a : A) :
    (ρ a).asHom ≫ (f ≫ g) = (f ≫ g) ≫ (τ ((ψ.comp χ) a)).asHom := by
  rw [← Category.assoc, hf a, Category.assoc, hg (χ a), Category.assoc]

/-- **The composed actual coefficient maps retain the quotient scalar-intertwining equation.**
For the original `r,ρ,σ,χ,f,hf` and `τ,ψ,g,hg`, degree `m` and `z ∈ Q_rᵐ(S)`,
\(Q(g)Q(f)(a\cdot z)=(\psi\chi)(a)\cdot Q(g)Q(f)(z)\).

Source: the original composed coefficient square and actual quotient functor laws.
-/
include hf in
theorem quotientCoefficient_intertwining_comp {D : Type uD} [Ring D]
    {U : KernelObstructionDiagram C} (τ : D →+* End U) (ψ : B →+* D) (g : T ⟶ U)
    (hg : ∀ b : B, (σ b).asHom ≫ g = g ≫ (τ (ψ b)).asHom)
    (m : ℕ) (a : A) (z : (quotientFunctor r m).obj S) :
    ((quotientFunctor r m).map g).hom
        (((quotientFunctor r m).map f).hom (quotientCoefficient r S ρ m a z)) =
      quotientCoefficient r U τ m ((ψ.comp χ) a)
        (((quotientFunctor r m).map g).hom (((quotientFunctor r m).map f).hom z)) := by
  rw [quotientCoefficient_intertwining r ρ σ χ f hf,
    quotientCoefficient_intertwining r σ τ ψ g hg]

/-- **The earned range comparison carries the same original coefficient intertwiner.**
For actual `r,ρ,σ,χ,f,hf`, `n+1=m` and `z ∈ Q_rᵐ(S)`,
the range image of \(Q(f)(a\cdot z)\) equals the range image of
\(\chi(a)\cdot Q(f)(z)\). The comparison is the already-earned natural Iso.

Source: the actual quotient scalar square and earned range comparison.
-/
include hf in
theorem quotientCoefficient_intertwining_range {n m : ℕ} (h : n + 1 = m)
    (a : A) (z : (quotientFunctor r m).obj S) :
    ((quotientRangeIso r h).hom.app T).hom
        (((quotientFunctor r m).map f).hom (quotientCoefficient r S ρ m a z)) =
      ((quotientRangeIso r h).hom.app T).hom
        (quotientCoefficient r T σ m (χ a) (((quotientFunctor r m).map f).hom z)) :=
  congrArg ((quotientRangeIso r h).hom.app T).hom
    (quotientCoefficient_intertwining r ρ σ χ f hf m a z)

end CategoryTheory.Abelian.Ext.KernelObstructionDiagram
