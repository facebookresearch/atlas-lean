/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.HomCongr

/-!
# Actual additive coefficient functors and native isomorphisms transport endomorphism rings

The native mapEnd monoid map receives its actual additive laws.
Native homCongr transports the original endomorphism ring along an
earned object isomorphism, retaining the actual composition order.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace MathlibExt.ScalarBoundaryObservation

open CategoryTheory

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]

/-- **The native functor-end map is an actual additive ring homomorphism.**
Fix preadditive categories \(C,D\) with independent object and morphism
universes. Functors and isomorphisms here are the actual displayed
coefficient maps; all endomorphism rings retain their original objects.

For an actual additive \(F:C\to D\), the native mapEnd sends
\(f\in\mathrm{End}(X)\) to \(\mathrm{End.of}(F(f))\).
Its zero and addition laws use the given structural additivity of the actual functor.

Source: derived here.
-/
def additiveFunctorEndRingMap (F : C ⥤ D) [F.Additive] (X : C) : End X →+* End (F.obj X) where
  toFun := F.mapEnd
  map_one' := (F.mapEnd (X := X)).map_one
  map_mul' f g := (F.mapEnd (X := X)).map_mul f g
  map_zero' := by
    apply (End.homEquiv).injective
    change F.map (End.addEquiv (X := X) 0) = End.addEquiv (X := F.obj X) 0
    rw [map_zero, F.map_zero, map_zero]
  map_add' f g := by
    apply (End.homEquiv).injective
    change F.map (End.addEquiv (X := X) (f + g)) =
      End.addEquiv (X := F.obj X) (F.mapEnd f + F.mapEnd g)
    rw [map_add, F.map_add, map_add] <;> rfl

/-- **Faithful actual coefficient functors retain original endomorphism equality.**
Fix preadditive categories \(C,D\) with independent object and morphism
universes. Functors and isomorphisms here are the actual displayed
coefficient maps; all endomorphism rings retain their original objects.

If the actual \(F\) is faithful, its native end-ring map is injective.
No fullness or desired-isomorphism premise is required.

Source: derived here.
-/
theorem additiveFunctorEndRingMap_injective (F : C ⥤ D) [F.Additive] [F.Faithful] (X : C) :
    Function.Injective (additiveFunctorEndRingMap F X) := by
  intro f g h
  apply (End.homEquiv).injective
  apply F.map_injective
  exact congrArg End.asHom h

/-- **A native object isomorphism transports the original endomorphism ring.**
Fix preadditive categories \(C,D\) with independent object and morphism
universes. Functors and isomorphisms here are the actual displayed
coefficient maps; all endomorphism rings retain their original objects.

For an actual \(e:X\simeq Y\), the native homCongr map sends
\(f\mapsto e^{-1}fe\). It retains the original End multiplication convention
and preadditive coefficient addition.

Source: derived here.
-/
def isoEndRingEquiv {X Y : C} (e : X ≅ Y) : End X ≃+* End Y where
  toEquiv := End.homEquiv.trans ((Iso.homCongr e e).trans End.homEquiv.symm)
  map_mul' f g := by
    apply (End.homEquiv).injective
    change Iso.homCongr e e (g.asHom ≫ f.asHom) =
      Iso.homCongr e e g.asHom ≫ Iso.homCongr e e f.asHom
    exact Iso.homCongr_comp e e e g.asHom f.asHom
  map_add' f g := by
    apply (End.homEquiv).injective
    change Iso.homCongr e e (End.addEquiv (X := X) (f + g)) =
      End.addEquiv (X := Y)
        (End.of (Iso.homCongr e e f.asHom) + End.of (Iso.homCongr e e g.asHom))
    rw [map_add, map_add]
    simp [Iso.homCongr, Preadditive.comp_add, Preadditive.add_comp]

/-- **The actual ring transport keeps the native homCongr coefficient formula.**
Fix preadditive categories \(C,D\) with independent object and morphism
universes. Functors and isomorphisms here are the actual displayed
coefficient maps; all endomorphism rings retain their original objects.

For the same original \(e,f\), the represented underlying morphism is
exactly \(e^{-1}\gg f\gg e\), retaining the original source and target maps.

Source: derived here.
-/
theorem isoEndRingEquiv_asHom {X Y : C} (e : X ≅ Y) (f : End X) :
    (isoEndRingEquiv e f).asHom = Iso.homCongr e e f.asHom := rfl

end MathlibExt.ScalarBoundaryObservation
