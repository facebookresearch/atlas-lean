/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.KernelObstructionCoefficientPowers

/-!
# Actual graded coefficient modules and semilinear quotient maps

The previously-proved original coefficient action supplies a module structure
on each obstruction quotient. The ring representation is actual diagram data;
all module laws use its native mapped endomorphisms. Original diagram maps
intertwining two representations therefore have a unique semilinear refinement
of their native additive quotient map.

The structures are specific to the earned obstruction quotient. No new Ext,
kernel, image, or generic coefficient-module factory is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.KernelObstructionDiagram

universe u v w uA uB

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (r : Retract X Y) {A : Type uA} [Ring A]
  (S : KernelObstructionDiagram C) (ρ : A →+* End S)

/-- **The original mapped coefficient action supplies the actual graded quotient module.**
For `r`, actual diagram `S`, ring `A`, representation `ρ : A → End S`, and degree `m`,
the scalar action on \(Q_r^m(S)\) is \(a\cdot z=Q_r^m(\rho(a))(z)\).
Every module axiom is proved from the original native coefficient map.

Source: the original coefficient unit, multiplication, addition and zero laws.
-/
def quotientModule (m : ℕ) : Module A ((quotientFunctor r m).obj S) where
  smul := quotientCoefficient r S ρ m
  one_smul := quotientCoefficient_one r S ρ m
  mul_smul := quotientCoefficient_mul r S ρ m
  smul_zero := quotientCoefficient_zero_class r S ρ m
  smul_add := quotientCoefficient_add_class r S ρ m
  add_smul := quotientCoefficient_add r S ρ m
  zero_smul := quotientCoefficient_zero r S ρ m

/-- **The actual quotient module scalar is the original coefficient map.**
For `r,S,ρ,m`, \(a\cdot z=Q_r^m(\rho(a))(z)\) under the module just proved.

Source: the original mapped action.
-/
theorem quotientModule_smul (m : ℕ) (a : A) (z : (quotientFunctor r m).obj S) :
    letI := quotientModule r S ρ m
    a • z = quotientCoefficient r S ρ m a z := rfl

/-- **The original coefficient intertwiner refines uniquely to a semilinear quotient map.**
For actual diagrams `S,T`, rings `A,B`, `ρ,σ`, scalar homomorphism `χ:A→B`,
and native `f:S→T` with the original coefficient square, exactly one
\(\chi\)-semilinear map has additive map `Q_rᵐ(f)`.
The two module structures are the actual mapped actions proved above.

Source: the original quotient coefficient-intertwining equation.
-/
theorem quotientModule_unique_semilinear {B : Type uB} [Ring B]
    {T : KernelObstructionDiagram C} (σ : B →+* End T) (χ : A →+* B) (f : S ⟶ T)
    (hf : ∀ a : A, (ρ a).asHom ≫ f = f ≫ (σ (χ a)).asHom) (m : ℕ) :
    letI := quotientModule r S ρ m
    letI := quotientModule r T σ m
    ∃! L : (quotientFunctor r m).obj S →ₛₗ[χ] (quotientFunctor r m).obj T,
      L.toAddMonoidHom = ((quotientFunctor r m).map f).hom := by
  letI := quotientModule r S ρ m
  letI := quotientModule r T σ m
  let L : (quotientFunctor r m).obj S →ₛₗ[χ] (quotientFunctor r m).obj T :=
    { ((quotientFunctor r m).map f).hom with
      map_smul' := fun a z => quotientCoefficient_intertwining r ρ σ χ f hf m a z }
  refine ⟨L, rfl, ?_⟩
  intro L' hL'
  apply LinearMap.ext
  intro z
  exact congrArg (fun g : (quotientFunctor r m).obj S →+ (quotientFunctor r m).obj T => g z) hL'

/-- **The actual coefficient module is compatible with original noninvertible scalar maps.**
For `χ:A→B`, actual source/target representations and an original intertwiner `f`,
the native quotient image of \(a\cdot z\) equals \(\chi(a)\cdot Q(f)(z)\)
in the two actual modules. There is no invertibility assumption on `χ` or `f`.

Source: the proved original coefficient quotient square.
-/
theorem quotientModule_semilinear_equation {B : Type uB} [Ring B]
    {T : KernelObstructionDiagram C} (σ : B →+* End T) (χ : A →+* B) (f : S ⟶ T)
    (hf : ∀ a : A, (ρ a).asHom ≫ f = f ≫ (σ (χ a)).asHom)
    (m : ℕ) (a : A) (z : (quotientFunctor r m).obj S) :
    letI := quotientModule r S ρ m
    letI := quotientModule r T σ m
    ((quotientFunctor r m).map f).hom (a • z) = χ a • ((quotientFunctor r m).map f).hom z := by
  exact quotientCoefficient_intertwining r ρ σ χ f hf m a z

end CategoryTheory.Abelian.Ext.KernelObstructionDiagram
