/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionRestriction

/-!
# Actual semilinear obstruction maps and composition

An original diagram map over a ring homomorphism is a map to the restricted
coefficient diagram. Its quotient map is a native linear morphism to the
restricted module. The chart makes semilinearity and composition explicit on
the original quotient classes, without adding an expected quotient map as data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian.Ext.KernelObstructionDiagram

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA uB uD

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} {B : Type uB} {D : Type uD} [Ring A] [Ring B] [Ring D]
  {X Y : C} (r : Retract X Y)

/-- **An original semilinear diagram map gives its native restricted-module morphism.**
For `χ:A→B`, `S` over `A`, `T` over `B`, and the actual map
`f:S→restrictObject χ T`, the underlying function is \(Q_r^m(f.map)\).

Source: the actual linear quotient map followed by its scalar-restriction chart.
-/
def semilinearMorphism (χ : A →+* B)
    {S : CoefficientObstructionDiagram C A} {T : CoefficientObstructionDiagram C B}
    (f : S ⟶ restrictObject χ T) (m : ℕ) :
    coefficientObject r S m ⟶
      (ModuleCat.restrictScalars χ).obj (coefficientObject r T m) :=
  coefficientMap r f m ≫ (restrictModuleIso r χ T m).hom

/-- **The semilinear module morphism retains the actual additive quotient map.**
For `f:S→restrictObject χ T` and a class `z`, its value is \(Q_r^m(f.map)(z)\).

Source: the original identity-group restriction chart.
-/
theorem semilinearMorphism_apply (χ : A →+* B)
    {S : CoefficientObstructionDiagram C A} {T : CoefficientObstructionDiagram C B}
    (f : S ⟶ restrictObject χ T) (m : ℕ) (z : coefficientObject r S m) :
    (semilinearMorphism r χ f m).hom z = ((quotientFunctor r m).map f.map).hom z := rfl

/-- **The native restricted-module map satisfies the original semilinear equation.**
For `χ:A→B` and the actual map `f`,
\(Q(f)(a z)=\chi(a)Q(f)(z)\) in the original `B`-coefficient quotient module.

Source: the native linear-map scalar law and original scalar restriction.
-/
theorem semilinearMorphism_smul (χ : A →+* B)
    {S : CoefficientObstructionDiagram C A} {T : CoefficientObstructionDiagram C B}
    (f : S ⟶ restrictObject χ T) (m : ℕ) (a : A) (z : coefficientObject r S m) :
    (semilinearMorphism r χ f m).hom (a • z) =
      χ a • ((quotientFunctor r m).map f.map).hom z :=
  (semilinearMorphism r χ f m).hom.map_smul a z

/-- **The actual additive quotient representative determines its module refinement uniquely.**
For `χ:A→B` and actual `f`, any native linear map to the restricted target whose
underlying function is \(Q(f.map)\) equals `semilinearMorphism`.

Source: extensionality of native module morphisms on the original quotient classes.
-/
theorem semilinearMorphism_unique (χ : A →+* B)
    {S : CoefficientObstructionDiagram C A} {T : CoefficientObstructionDiagram C B}
    (f : S ⟶ restrictObject χ T) (m : ℕ)
    (L : coefficientObject r S m ⟶
      (ModuleCat.restrictScalars χ).obj (coefficientObject r T m))
    (hL : ∀ z, L.hom z = ((quotientFunctor r m).map f.map).hom z) :
    L = semilinearMorphism r χ f m := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact hL

/-- **Original semilinear diagram maps compose over the composite ring homomorphism.**
For `χ:A→B`, `ψ:B→D`, actual `f:S→Resχ T`, and `g:T→Resψ U`, the underlying
diagram map is \(g.map\circ f.map\), with coefficient ring map \(\psi\chi\).

Source: the original coefficient diagram composition and scalar restriction.
-/
def semilinearDiagramComp (χ : A →+* B) (ψ : B →+* D)
    {S : CoefficientObstructionDiagram C A} {T : CoefficientObstructionDiagram C B}
    {U : CoefficientObstructionDiagram C D}
    (f : S ⟶ restrictObject χ T) (g : T ⟶ restrictObject ψ U) :
    S ⟶ restrictObject (ψ.comp χ) U :=
  f ≫ (restrictFunctor χ).map g

/-- **The actual semilinear module maps compose with the native scalar chart.**
For the original `χ,ψ,f,g`, the map over \(\psi\chi\) equals the two original
maps followed by the inverse native composition chart for scalar restriction.

Source: native quotient-map composition and identity on the restriction coordinates.
-/
theorem semilinearMorphism_comp (χ : A →+* B) (ψ : B →+* D)
    {S : CoefficientObstructionDiagram C A} {T : CoefficientObstructionDiagram C B}
    {U : CoefficientObstructionDiagram C D}
    (f : S ⟶ restrictObject χ T) (g : T ⟶ restrictObject ψ U) (m : ℕ) :
    semilinearMorphism r (ψ.comp χ) (semilinearDiagramComp χ ψ f g) m =
      semilinearMorphism r χ f m ≫
        (ModuleCat.restrictScalars χ).map (semilinearMorphism r ψ g m) ≫
        (ModuleCat.restrictScalarsComp χ ψ).inv.app (coefficientObject r U m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change ((quotientFunctor r m).map (f.map ≫ g.map)).hom z =
    ((quotientFunctor r m).map g.map).hom (((quotientFunctor r m).map f.map).hom z)
  rw [Functor.map_comp] <;> rfl

/-- **Actual semilinear composition sends each original scalar to its composite image.**
For the original maps `f,g` and `a:A`, their composite sends
\(a z\) to \(\psi(\chi(a))Q(g)(Q(f)(z))\).

Source: the actual semilinear equation for the composite coefficient map.
-/
theorem semilinearMorphism_comp_smul (χ : A →+* B) (ψ : B →+* D)
    {S : CoefficientObstructionDiagram C A} {T : CoefficientObstructionDiagram C B}
    {U : CoefficientObstructionDiagram C D}
    (f : S ⟶ restrictObject χ T) (g : T ⟶ restrictObject ψ U)
    (m : ℕ) (a : A) (z : coefficientObject r S m) :
    (semilinearMorphism r (ψ.comp χ) (semilinearDiagramComp χ ψ f g) m).hom (a • z) =
      ψ (χ a) • (((quotientFunctor r m).map g.map).hom
        (((quotientFunctor r m).map f.map).hom z)) := by
  rw [semilinearMorphism_smul]
  change ψ (χ a) • (((quotientFunctor r m).map (f.map ≫ g.map)).hom z) = _
  rw [Functor.map_comp] <;> rfl

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
