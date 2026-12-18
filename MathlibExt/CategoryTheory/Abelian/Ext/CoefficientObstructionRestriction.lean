/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionFunctor
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Scalar restriction on original obstruction coefficient diagrams

Restriction replaces only the actual coefficient representation by its
composition with a ring homomorphism. The original paired diagram and every
compatible map are retained. Its module-valued quotient agrees naturally with
native restriction of scalars, by the identity on the original quotient group.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian.Ext.KernelObstructionDiagram

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA uB uD

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : Type uA} {B : Type uB} {D : Type uD} [Ring A] [Ring B] [Ring D]

/-- **Scalar restriction retains the original diagram and its actual coefficient map.**
For rings `A,B`, `χ:A→B`, and coefficient diagram `S` over `B`, its coefficient
representation over `A` is \(a\mapsto\rho_S(\chi(a))\).

Source: composition of the actual ring representation with the original ring map.
-/
def restrictObject (χ : A →+* B) (S : CoefficientObstructionDiagram C B) :
    CoefficientObstructionDiagram C A :=
  ⟨S.diagram, S.coefficient.comp χ⟩

/-- **Scalar restriction is functorial on the original intertwining diagram maps.**
For `χ:A→B`, the functor keeps `f.map` and specializes its coefficient square to
`χ(a)`. No surjectivity, flatness, or isomorphism of `χ` is required.

Source: the original compatible map and its actual coefficient equation.
-/
def restrictFunctor (χ : A →+* B) :
    CoefficientObstructionDiagram C B ⥤ CoefficientObstructionDiagram C A where
  obj S := restrictObject χ S
  map f := ⟨f.map, fun a => f.commute (χ a)⟩
  map_id S := rfl
  map_comp f g := rfl

/-- **Scalar restriction preserves addition of the original coefficient diagram maps.**
For original `f,g:S→T` over `B`, the restricted underlying map is `f.map+g.map`.

Source: the unchanged original compatible maps and their additive-group operations.
-/
instance (χ : A →+* B) : (restrictFunctor (C := C) χ).Additive where
  map_add {S T} {f g} := by apply Hom.ext; rfl

/-- **Restriction by an identity ring map retains the original coefficient diagram.**
For an actual diagram `S` over `A`, \(\operatorname{Res}_{\mathrm{id}}S=S\).

Source: identity of the actual coefficient ring map.
-/
theorem restrictObject_id (S : CoefficientObstructionDiagram C A) :
    restrictObject (RingHom.id A) S = S := by
  cases S
  rfl

/-- **Successive restrictions retain the same original coefficient representation.**
For `χ:A→B`, `ψ:B→D`, and `S` over `D`,
\(\operatorname{Res}_{\chi}(\operatorname{Res}_{\psi}S)
=\operatorname{Res}_{\psi\chi}S\).

Source: associativity of actual ring-map composition.
-/
theorem restrictObject_comp (χ : A →+* B) (ψ : B →+* D)
    (S : CoefficientObstructionDiagram C D) :
    restrictObject χ (restrictObject ψ S) = restrictObject (ψ.comp χ) S := rfl

variable [HasExt.{w} C] {X Y : C} (r : Retract X Y)

/-- **The restricted quotient module is the native restriction of its original module.**
For `χ:A→B`, `S` over `B`, source retract `r`, and degree `m`, the isomorphism
\(Q_r^m(\operatorname{Res}_{\chi}S)\cong\operatorname{Res}_{\chi}Q_r^m(S)\)
is the identity on the actual quotient group.

Source: the published coefficient restriction law and native `restrictScalars`.
-/
def restrictModuleIso (χ : A →+* B) (S : CoefficientObstructionDiagram C B) (m : ℕ) :
    coefficientObject r (restrictObject χ S) m ≅
      (ModuleCat.restrictScalars χ).obj (coefficientObject r S m) :=
  LinearEquiv.toModuleIso
    { AddEquiv.refl _ with
      map_smul' := fun a z => quotientCoefficient_restrict r S.diagram S.coefficient
        χ m a z }

/-- **The scalar-restriction chart retains every original quotient class.**
For an original class `z`, both directions of the chart act by \(z\mapsto z\).

Source: the actual identity additive equivalence underlying the restriction chart.
-/
theorem restrictModuleIso_hom_apply (χ : A →+* B)
    (S : CoefficientObstructionDiagram C B) (m : ℕ)
    (z : coefficientObject r (restrictObject χ S) m) :
    (restrictModuleIso r χ S m).hom.hom z = z := rfl

/-- **Restriction commutes with every original coefficient quotient map.**
For `f:S→T` over `B`, its actual quotient map after scalar restriction satisfies
\(\operatorname{Res}_{\chi}Q(f)\,e_S=e_TQ(\operatorname{Res}_{\chi}f)\).

Source: the unchanged original quotient map and native scalar restriction.
-/
theorem restrictModuleIso_naturality (χ : A →+* B)
    {S T : CoefficientObstructionDiagram C B} (f : S ⟶ T) (m : ℕ) :
    coefficientMap r ((restrictFunctor χ).map f) m ≫
        (restrictModuleIso r χ T m).hom =
      (restrictModuleIso r χ S m).hom ≫
        (ModuleCat.restrictScalars χ).map (coefficientMap r f m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

/-- **The actual module-valued quotient naturally commutes with scalar restriction.**
For `χ:A→B` and degree `m`, the components are the original identity-group charts:
\(\operatorname{ResDiagram}_{\chi}\,Q_A\cong Q_B\,\operatorname{ResModule}_{\chi}\).

Source: the actual restriction charts and their original-map naturality.
-/
def restrictQuotientIso (χ : A →+* B) (m : ℕ) :
    restrictFunctor χ ⋙ coefficientFunctor r m ≅
      coefficientFunctor r m ⋙ ModuleCat.restrictScalars χ :=
  NatIso.ofComponents (fun S => restrictModuleIso r χ S m)
    (fun f => restrictModuleIso_naturality r χ f m)

/-- **The two scalar-restriction paths agree in native module coordinates.**
For `χ:A→B`, `ψ:B→D`, and `S` over `D`, the direct restriction chart equals the
successive charts followed by native `restrictScalarsComp` in the inverse direction.

Source: identity on the actual quotient classes and native composition of restriction.
-/
theorem restrictModuleIso_comp (χ : A →+* B) (ψ : B →+* D)
    (S : CoefficientObstructionDiagram C D) (m : ℕ) :
    (restrictModuleIso r (ψ.comp χ) S m).hom =
      (restrictModuleIso r χ (restrictObject ψ S) m).hom ≫
        (ModuleCat.restrictScalars χ).map (restrictModuleIso r ψ S m).hom ≫
        (ModuleCat.restrictScalarsComp χ ψ).inv.app (coefficientObject r S m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
