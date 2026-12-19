/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.MayerVietoris
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Comparison with an ordinary pushout

The ordinary pushout of a span of integer cochain complexes is the cokernel
of its signed span map. This is the native abelian-category cokernel
description. Its canonical cone descendant gives the comparison from the
homotopy pushout to the ordinary pushout.

The comparison is a quasi-isomorphism when the signed span map is
degreewise monomorphic. Monicity of either leg is a sufficient condition,
proved by its biproduct projection. No such condition is part of the
homotopy-pushout construction or its Mayer–Vietoris sequence.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.HomotopyPushout

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (g : X ⟶ Z)

/-- The canonical biproduct map to the ordinary pushout. -/
abbrev ordinaryTargetMap : Y ⊞ Z ⟶ pushout f g :=
  CategoryTheory.Abelian.BiproductToPushoutIsCokernel.biproductToPushout f g

/-- The ordinary pushout is the third term of the signed-span cokernel sequence. -/
def ordinarySequence : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (signedSpanMap f g) (ordinaryTargetMap f g) (by
    simp [signedSpanMap, ordinaryTargetMap,
      CategoryTheory.Abelian.BiproductToPushoutIsCokernel.biproductToPushout])

/-- The cokernel structure is the native universal property of the ordinary pushout. -/
def ordinarySequenceIsCokernel :
    IsColimit (CokernelCofork.ofπ (ordinarySequence f g).g (ordinarySequence f g).zero) :=
  CategoryTheory.Abelian.BiproductToPushoutIsCokernel.isColimitBiproductToPushout f g

/-- The signed-span ordinary sequence is exact without a monicity premise. -/
theorem ordinarySequence_exact : (ordinarySequence f g).Exact :=
  (ordinarySequence f g).exact_of_g_is_cokernel (ordinarySequenceIsCokernel f g)

/-- The map to the ordinary pushout is an epimorphism. -/
theorem ordinaryTargetMap_epi : Epi (ordinaryTargetMap f g) :=
  epi_of_isColimit_cofork (ordinarySequenceIsCokernel f g)

/-- The canonical comparison is the native descendant of the signed-span short complex. -/
def comparison : obj f g ⟶ pushout f g :=
  mappingCone.descShortComplex (ordinarySequence f g)

@[reassoc (attr := simp)]
theorem left_comparison : left f g ≫ comparison f g = pushout.inl f g := by
  simp [left, comparison, ordinarySequence, ordinaryTargetMap,
    CategoryTheory.Abelian.BiproductToPushoutIsCokernel.biproductToPushout,
    Category.assoc]

@[reassoc (attr := simp)]
theorem right_comparison : right f g ≫ comparison f g = pushout.inr f g := by
  simp [right, comparison, ordinarySequence, ordinaryTargetMap,
    CategoryTheory.Abelian.BiproductToPushoutIsCokernel.biproductToPushout,
    Category.assoc]

/-- Monicity of the left leg gives monicity of the signed span map by projection. -/
theorem signedSpanMap_mono_of_left [Mono f] : Mono (signedSpanMap f g) where
  right_cancellation a b h := by
    apply (cancel_mono f).1
    simpa only [Category.assoc, signedSpanMap_fst] using
      congrArg (fun z => z ≫ biprod.fst) h

/-- Monicity of the right leg also gives monicity of the signed span map. -/
theorem signedSpanMap_mono_of_right [Mono g] : Mono (signedSpanMap f g) where
  right_cancellation a b h := by
    apply (cancel_mono g).1
    have h' := congrArg (fun z => z ≫ biprod.snd) h
    simpa only [Category.assoc, signedSpanMap_snd, Preadditive.comp_neg, neg_inj] using h'

/-- Degreewise monicity is sufficient for monicity in the category of complexes. -/
theorem signedSpanMap_mono_of_degreewise
    (h : ∀ n : ℤ, Mono ((signedSpanMap f g).f n)) : Mono (signedSpanMap f g) :=
  HomologicalComplex.mono_of_mono_f (signedSpanMap f g) h

/-- A degreewise retraction earns the monicity condition, rather than assuming the
desired ordinary-pushout comparison. -/
theorem signedSpanMap_mono_of_degreewise_retraction
    (r : ∀ n : ℤ, (Y ⊞ Z).X n ⟶ X.X n)
    (hr : ∀ n : ℤ, (signedSpanMap f g).f n ≫ r n = 𝟙 (X.X n)) :
    Mono (signedSpanMap f g) := by
  apply signedSpanMap_mono_of_degreewise
  intro n
  exact
    { right_cancellation := fun a b h => by
        have h' := congrArg (fun z => z ≫ r n) h
        simpa only [Category.assoc, hr n, Category.comp_id] using h' }

/-- The signed-span ordinary sequence is short exact when its first map is mono. -/
theorem ordinarySequence_shortExact [Mono (signedSpanMap f g)] :
    (ordinarySequence f g).ShortExact where
  exact := ordinarySequence_exact f g
  mono_f := inferInstance
  epi_g := ordinaryTargetMap_epi f g

/-- The cone comparison is a quasi-isomorphism under the earned monicity condition. -/
theorem comparison_quasiIso [Mono (signedSpanMap f g)] : QuasiIso (comparison f g) :=
  mappingCone.quasiIso_descShortComplex (ordinarySequence_shortExact f g)

/-- Degreewise monicity of the signed span gives the ordinary-pushout comparison. -/
theorem comparison_quasiIso_of_degreewise
    (h : ∀ n : ℤ, Mono ((signedSpanMap f g).f n)) : QuasiIso (comparison f g) := by
  letI := signedSpanMap_mono_of_degreewise f g h
  exact comparison_quasiIso f g

/-- A mono left leg gives the comparison, with no condition on the other leg. -/
theorem comparison_quasiIso_of_left [Mono f] : QuasiIso (comparison f g) := by
  letI := signedSpanMap_mono_of_left f g
  exact comparison_quasiIso f g

/-- A mono right leg gives the comparison, with no condition on the other leg. -/
theorem comparison_quasiIso_of_right [Mono g] : QuasiIso (comparison f g) := by
  letI := signedSpanMap_mono_of_right f g
  exact comparison_quasiIso f g

/-- A supplied degreewise retraction also gives the comparison. -/
theorem comparison_quasiIso_of_degreewise_retraction
    (r : ∀ n : ℤ, (Y ⊞ Z).X n ⟶ X.X n)
    (hr : ∀ n : ℤ, (signedSpanMap f g).f n ≫ r n = 𝟙 (X.X n)) :
    QuasiIso (comparison f g) := by
  letI := signedSpanMap_mono_of_degreewise_retraction f g r hr
  exact comparison_quasiIso f g

end CochainComplex.HomotopyPushout

