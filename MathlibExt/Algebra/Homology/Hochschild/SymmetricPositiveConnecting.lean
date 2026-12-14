/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricPositiveCoefficientDiagrams
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Original connecting maps and low-degree positive shuffle homology

The actual short exact relation–raw–quotient sequence supplies its native homology
connecting map and all three exact segments. Native sequence naturality applies to
the already constructed coefficient maps, including the actual restricted sequence.
The original lift equation retains the raw tensor before its quotient projection.

Both-positive relations vanish in degrees zero and one. Their homology vanishes there,
so the original raw projection is an isomorphism on degree-one homology. This comparison
and its coefficient square are earned for arbitrary original coefficient modules.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v₁ v₂ v₃ z

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable {k : Type u} [CommRing k]
  {A : Type v₁} [CommRing A] [Algebra k A]
  {B : Type v₂} [CommRing B] [Algebra k B]
  {M N : Type (max u v₁ v₂ v₃ z)} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module B N]
  [SMulCommClass k A M] [SMulCommClass k B N]
  [IsScalarTower k A M] [IsScalarTower k B N]

/-- The connecting map of the same original algebra-linear positive quotient sequence. -/
def algebraPositiveConnecting (n : ℕ) :
    (algebraPositiveQuotientComplex k A M).homology (n + 1) ⟶
      (algebraPositiveRelationComplex k A M).homology n :=
  (algebraPositiveShortComplex_shortExact (k := k) (A := A) (M := M)).δ (n + 1) n rfl

@[reassoc (attr := simp)]
theorem algebraPositiveConnecting_comp_inclusion (n : ℕ) :
    algebraPositiveConnecting (k := k) (A := A) (M := M) n ≫
      HomologicalComplex.homologyMap (algebraPositiveRelationInclusion k A M) n = 0 :=
  (algebraPositiveShortComplex_shortExact (k := k) (A := A) (M := M)).δ_comp (n + 1) n rfl

@[reassoc (attr := simp)]
theorem algebraPositiveProjection_comp_connecting (n : ℕ) :
    HomologicalComplex.homologyMap (algebraRawPositiveProjection k A M) (n + 1) ≫
      algebraPositiveConnecting (k := k) (A := A) (M := M) n = 0 :=
  (algebraPositiveShortComplex_shortExact (k := k) (A := A) (M := M)).comp_δ (n + 1) n rfl

/-- The first original exact segment after the positive connecting map. -/
theorem algebraPositiveConnecting_exact₁ (n : ℕ) :
    (ShortComplex.mk (algebraPositiveConnecting (k := k) (A := A) (M := M) n)
      (HomologicalComplex.homologyMap (algebraPositiveRelationInclusion k A M) n)
      (algebraPositiveConnecting_comp_inclusion n)).Exact :=
  (algebraPositiveShortComplex_shortExact (k := k) (A := A) (M := M)).homology_exact₁
    (n + 1) n rfl

/-- Exactness between the original relation, raw and positive homology objects. -/
theorem algebraPositiveConnecting_exact₂ (n : ℕ) :
    ((algebraPositiveShortComplex (k := k) (A := A) (M := M)).map
      (HomologicalComplex.homologyFunctor (ModuleCat.{max u v₁ v₂ v₃ z} A)
        (ComplexShape.down ℕ) n)).Exact :=
  (algebraPositiveShortComplex_shortExact (k := k) (A := A) (M := M)).homology_exact₂ n

/-- The exact original raw–positive–relation segment. -/
theorem algebraPositiveConnecting_exact₃ (n : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (algebraRawPositiveProjection k A M) (n + 1))
      (algebraPositiveConnecting (k := k) (A := A) (M := M) n)
      (algebraPositiveProjection_comp_connecting n)).Exact :=
  (algebraPositiveShortComplex_shortExact (k := k) (A := A) (M := M)).homology_exact₃
    (n + 1) n rfl

/-- The restricted target retains its own actual native connecting map. -/
def algebraPositiveRestrictedConnecting (g : A →ₐ[k] B) (n : ℕ) :
    (((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (algebraPositiveQuotientComplex k B N)).homology (n + 1) ⟶
      (((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (algebraPositiveRelationComplex k B N)).homology n :=
  (algebraPositiveShortComplex_restrict_shortExact (k := k) (A := A) (N := N) g).δ
    (n + 1) n rfl

/-- Native connecting naturality for the original three semilinear coefficient maps. -/
theorem algebraPositiveConnecting_restricted_naturality (g : A →ₐ[k] B)
    (f : M →ₗ[k] N) (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    algebraPositiveConnecting (k := k) (A := A) (M := M) n ≫
        HomologicalComplex.homologyMap (algebraPositiveRelationMap g f hf) n =
      HomologicalComplex.homologyMap
          (algebraPositiveQuotientMap.{u, v₁, v₂, max v₃ z} g f hf) (n + 1) ≫
        algebraPositiveRestrictedConnecting (k := k) (A := A) (N := N) g n :=
  HomologicalComplex.HomologySequence.δ_naturality (algebraPositiveShortComplexMap g f hf)
    (algebraPositiveShortComplex_shortExact (k := k) (A := A) (M := M))
    (algebraPositiveShortComplex_restrict_shortExact (k := k) (A := A) (N := N) g)
    (n + 1) n rfl

/-- The original relation lift is a cycle, using its actual raw lift and boundary. -/
theorem algebraPositiveRelationLift_isCycle (n : ℕ)
    {D : ModuleCat.{max u v₁ v₂ v₃ z} A}
    (y : D ⟶ (algebraRawComplex k A M).X (n + 1))
    (z : D ⟶ (algebraPositiveRelationComplex k A M).X n)
    (hz : z ≫ (algebraPositiveRelationInclusion k A M).f n =
      y ≫ (algebraRawComplex k A M).d (n + 1) n) :
    z ≫ (algebraPositiveRelationComplex k A M).d n ((ComplexShape.down ℕ).next n) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let j := (ComplexShape.down ℕ).next n
  have hc := ConcreteCategory.congr_hom
    ((algebraPositiveRelationInclusion k A M).comm n j) (z.hom x)
  have hl := ConcreteCategory.congr_hom hz x
  have hd := ConcreteCategory.congr_hom
    ((algebraRawComplex k A M).d_comp_d (n + 1) n j) (y.hom x)
  change (((algebraPositiveRelationComplex k A M).d n j).hom (z.hom x)).val = 0
  calc
    _ = ((algebraRawComplex k A M).d n j).hom (z.hom x).val := hc.symm
    _ = ((algebraRawComplex k A M).d n j).hom
        (((algebraRawComplex k A M).d (n + 1) n).hom (y.hom x)) :=
      congrArg ((algebraRawComplex k A M).d n j).hom hl
    _ = 0 := hd

/-- Native connecting readout with both original lifts before any quotient comparison. -/
theorem algebraPositiveConnecting_original_lift (n : ℕ)
    {D : ModuleCat.{max u v₁ v₂ v₃ z} A}
    (x : D ⟶ (algebraPositiveQuotientComplex k A M).X (n + 1))
    (hx : x ≫ (algebraPositiveQuotientComplex k A M).d (n + 1) n = 0)
    (y : D ⟶ (algebraRawComplex k A M).X (n + 1))
    (hy : y ≫ (algebraRawPositiveProjection k A M).f (n + 1) = x)
    (z : D ⟶ (algebraPositiveRelationComplex k A M).X n)
    (hz : z ≫ (algebraPositiveRelationInclusion k A M).f n =
      y ≫ (algebraRawComplex k A M).d (n + 1) n) :
    (algebraPositiveQuotientComplex k A M).liftCycles x n
        ((ComplexShape.down ℕ).next_eq' rfl) hx ≫
        (algebraPositiveQuotientComplex k A M).homologyπ (n + 1) ≫
        algebraPositiveConnecting (k := k) (A := A) (M := M) n =
      (algebraPositiveRelationComplex k A M).liftCycles z ((ComplexShape.down ℕ).next n) rfl
          (algebraPositiveRelationLift_isCycle n y z hz) ≫
        (algebraPositiveRelationComplex k A M).homologyπ n := by
  exact (algebraPositiveShortComplex_shortExact (k := k) (A := A) (M := M)).δ_eq
    (n + 1) n rfl x hx y hy z hz ((ComplexShape.down ℕ).next n) rfl

/-- The relation complex has zero original terms below the first possible positive product. -/
theorem algebraPositiveRelationComplex_isZero_X (n : ℕ) (hn : n ≤ 1) :
    IsZero ((algebraPositiveRelationComplex k A M).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx := x.property
  rw [algebraPositiveRelations_low k A M n hn] at hx
  exact (Submodule.mem_bot A).1 hx

/-- The corresponding original relation homology objects are zero. -/
theorem algebraPositiveRelationComplex_isZero_homology (n : ℕ) (hn : n ≤ 1) :
    IsZero ((algebraPositiveRelationComplex k A M).homology n) := by
  have hx := algebraPositiveRelationComplex_isZero_X (k := k) (A := A) (M := M) n hn
  have hc := IsZero.of_mono ((algebraPositiveRelationComplex k A M).iCycles n) hx
  exact IsZero.of_epi ((algebraPositiveRelationComplex k A M).homologyπ n) hc

/-- Degree-one homology of the original raw projection is an earned isomorphism. -/
instance algebraRawPositiveHomologyOne_isIso :
    IsIso (HomologicalComplex.homologyMap (algebraRawPositiveProjection k A M) 1) := by
  let hS := algebraPositiveShortComplex_shortExact (k := k) (A := A) (M := M)
  have h₁ := algebraPositiveRelationComplex_isZero_homology (k := k) (A := A) (M := M)
    1 (by decide)
  have h₀ := algebraPositiveRelationComplex_isZero_homology (k := k) (A := A) (M := M)
    0 (by decide)
  letI : Mono (HomologicalComplex.homologyMap (algebraRawPositiveProjection k A M) 1) :=
    (hS.homology_exact₂ 1).mono_g (h₁.eq_of_src _ 0)
  letI : Epi (HomologicalComplex.homologyMap (algebraRawPositiveProjection k A M) 1) :=
    (hS.homology_exact₃ 1 0 rfl).epi_f (h₀.eq_of_tgt _ 0)
  exact isIso_of_mono_of_epi _

/-- The same original projection supplies the native degree-one homology isomorphism. -/
def algebraRawPositiveHomologyOneIso :
    (algebraRawComplex k A M).homology 1 ≅
      (algebraPositiveQuotientComplex k A M).homology 1 :=
  asIso (HomologicalComplex.homologyMap (algebraRawPositiveProjection k A M) 1)

/-- The earned degree-one comparison retains the original semilinear coefficient square. -/
@[reassoc]
theorem algebraRawPositiveHomologyOneIso_naturality (g : A →ₐ[k] B)
    (f : M →ₗ[k] N) (hf : ∀ a m, f (a • m) = g a • f m) :
    (algebraRawPositiveHomologyOneIso (k := k) (A := A) (M := M)).hom ≫
        algebraPositiveHomologyMap g f hf 1 =
      algebraRawHomologyMap g f hf 1 ≫ (ModuleCat.restrictScalars g.toRingHom).map
        (algebraRawPositiveHomologyOneIso (k := k) (A := B) (M := N)).hom :=
  algebraPositiveHomologyMap_projection g f hf 1

attribute [local instance] coefficientGroundModule coefficientGroundTower coefficientGroundSmulComm

/-- The native connecting map is natural in the actual coefficient-module functor. -/
def algebraPositiveCoefficientConnecting (n : ℕ) :
    algebraPositiveCoefficientHomologyFunctor.{u, v₁, max v₂ v₃ z} k A (n + 1) ⟶
      algebraPositiveRelationCoefficientFunctor.{u, v₁, max v₂ v₃ z} k A ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{max u v₁ v₂ v₃ z} A)
          (ComplexShape.down ℕ) n where
  app X := (algebraPositiveShortComplexOfModule_shortExact k A X).δ (n + 1) n rfl
  naturality X Y f :=
    (HomologicalComplex.HomologySequence.δ_naturality
      ((algebraPositiveShortComplexCoefficientFunctor k A).map f)
      (algebraPositiveShortComplexOfModule_shortExact k A X)
      (algebraPositiveShortComplexOfModule_shortExact k A Y) (n + 1) n rfl).symm

end ModuleCat.Algebra.Hochschild.Symmetric
