/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyPresentationMaps
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Original End operators and actual cycle-boundary homology obstructions

Canonical additive-functor End ring maps act on the earned coefficient homology
and its concrete native presentation. An operator kills a homology class exactly
when its actual original cycle image is a boundary. This gives a kernel criterion
for arbitrary homology vectors from actual cycle representatives, without an
assumed target operator or desired vanishing outcome.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y) (m : ℕ)

/-- **The existing coefficient homology functor is additive on original complex maps.**
For ring `A`, source `r`, and degree `m`, its three original quotient-module
components are additive, and native short-complex homology is additive.

Source: the published additive coefficient functor and native homology additivity.
-/
theorem coefficientHomologyFunctor_isAdditive :
    (coefficientHomologyFunctor (A := A) r m).Additive := by
  letI : ((coefficientFunctor (A := A) r m).mapShortComplex).Additive :=
    { map_add := by
        intro S T b c
        apply ShortComplex.Hom.ext
        all_goals exact (coefficientFunctor r m).map_add }
  exact inferInstanceAs ((coefficientFunctor (A := A) r m).mapShortComplex ⋙
    ShortComplex.homologyFunctor (ModuleCat.{w} A)).Additive

local instance : (coefficientHomologyFunctor (A := A) r m).Additive :=
  coefficientHomologyFunctor_isAdditive r m

local instance : (coefficientPresentationFunctor (A := A) r m).Additive :=
  (coefficientHomologyFunctor r m).additive_of_iso (coefficientHomologyPresentationNatIso r m)

variable (S : ShortComplex (CoefficientObstructionDiagram C A)) (e : End S)

/-- **The canonical original End actions commute with the earned homology presentation chart.**
For original `S,e,r,m`, the actual End ring maps satisfy
\(e_S H(e)=P(e)e_S\), with native End multiplication and original complex maps.

Source: the canonical additive-functor End maps and actual presentation naturality.
-/
theorem coefficientHomologyEnd_presentation :
    ((coefficientHomologyFunctor r m).mapEndRingHom S e).asHom ≫
        (coefficientHomologyPresentationIso r S m).hom =
      (coefficientHomologyPresentationIso r S m).hom ≫
        ((coefficientPresentationFunctor r m).mapEndRingHom S e).asHom :=
  coefficientHomologyPresentation_naturality r e.asHom m

/-- **An original End operator kills an actual class exactly when its cycle image is a boundary.**
For original `S,e,r,m` and `z∈Z_r^m(S)`,
\(H(e)[z]=0\iff Z(e)(z)\in B_r^m(S)\), using the actual native cycle map.

Source: original cycle-class naturality and the earned native boundary-zero criterion.
-/
theorem coefficientHomologyEnd_class_zero_iff (z : coefficientCycles r S m) :
    ((coefficientHomologyFunctor r m).mapEndRingHom S e).asHom.hom
        ((coefficientCycleClass r S m).hom z) = 0 ↔
      (coefficientCycleMap r e.asHom m).hom z ∈ coefficientBoundaries r S m := by
  have h := congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
    (coefficientHomologyFunctor r m).obj S => f.hom z)
    (coefficientCycleClass_naturality r e.asHom m)
  change ((coefficientHomologyFunctor r m).map e.asHom).hom
      ((coefficientCycleClass r S m).hom z) =
    (coefficientCycleClass r S m).hom ((coefficientCycleMap r e.asHom m).hom z) at h
  change ((coefficientHomologyFunctor r m).map e.asHom).hom
      ((coefficientCycleClass r S m).hom z) = 0 ↔ _
  rw [h]
  exact coefficientCycleClass_zero_iff r S m _

/-- **The actual kernel of an original homology End operator has cycle-boundary representatives.**
For original `S,e,r,m` and native homology vector `h`,
\(H(e)(h)=0\) iff some actual cycle `z` represents `h` and its original `Z(e)`
image belongs to the actual boundary submodule.

Source: earned cycle-class surjectivity and the original End class-zero criterion.
-/
theorem coefficientHomologyEnd_kernel_iff
    (h : (coefficientHomologyFunctor r m).obj S) :
    ((coefficientHomologyFunctor r m).mapEndRingHom S e).asHom.hom h = 0 ↔
      ∃ z : coefficientCycles r S m, (coefficientCycleClass r S m).hom z = h ∧
        (coefficientCycleMap r e.asHom m).hom z ∈ coefficientBoundaries r S m := by
  constructor
  · intro he
    obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r S m h
    refine ⟨z, hz, (coefficientHomologyEnd_class_zero_iff r m S e z).mp ?_⟩
    rwa [hz]
  · rintro ⟨z, hz, hb⟩
    rw [← hz]
    exact (coefficientHomologyEnd_class_zero_iff r m S e z).mpr hb

/-- **An original homology End operator is zero exactly when every actual cycle image
is a boundary.**
For original `S,e,r,m`, \(H(e)=0\iff Z(e)(Z_r^m(S))\subseteq B_r^m(S)\).
The zero operator is an earned conclusion, not a construction hypothesis.

Source: actual cycle representatives and the native class-kernel criterion.
-/
theorem coefficientHomologyEnd_zero_iff :
    (coefficientHomologyFunctor r m).mapEndRingHom S e = 0 ↔
      ∀ z : coefficientCycles r S m,
        (coefficientCycleMap r e.asHom m).hom z ∈ coefficientBoundaries r S m := by
  constructor
  · intro h z
    apply (coefficientHomologyEnd_class_zero_iff r m S e z).mp
    rw [h] <;> rfl
  · intro hb
    apply End.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r S m h
    change ((coefficientHomologyFunctor r m).mapEndRingHom S e).asHom.hom h = 0
    rw [← hz]
    exact (coefficientHomologyEnd_class_zero_iff r m S e z).mpr (hb z)

/-- **An original End power-zero identity gives actual homology and presentation operator bounds.**
For original `S,e,r,m` and `k` with `e^k=0`, the canonical two induced End operators
have the same power-zero bound. No homology-object vanishing is asserted.

Source: canonical additive-functor End ring maps on the original operator identity.
-/
theorem coefficientHomologyEnd_power_zero (k : ℕ) (he : e ^ k = 0) :
    ((coefficientHomologyFunctor r m).mapEndRingHom S e) ^ k = 0 ∧
      ((coefficientPresentationFunctor r m).mapEndRingHom S e) ^ k = 0 := by
  constructor
  · simpa only [map_pow, map_zero] using
      congrArg ((coefficientHomologyFunctor r m).mapEndRingHom S) he
  · simpa only [map_pow, map_zero] using
      congrArg ((coefficientPresentationFunctor r m).mapEndRingHom S) he

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
