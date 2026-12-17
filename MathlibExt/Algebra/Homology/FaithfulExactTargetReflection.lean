/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.MapHomologyIso
public import Mathlib.CategoryTheory.Balanced
public import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# **Faithful exact target detection of original homology maps**

Let $D,A$ be abelian and $E:D\to A$ faithful, additive and homology-preserving.
The native target homology chart identifies $H(E\phi)$ with $E(H\phi)$ for
every original complex map $\phi$. Faithfulness reflects monomorphisms and
epimorphisms, and the source is balanced, so it also reflects isomorphisms.
The resulting tests detect actual homology maps after target coefficients.

These statements concern applying $E$ to the homology objects themselves.
They do not assert that an exact faithful change of the source category
reflects arbitrary higher Ext classes or derived-model equivalences.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uD vD uA vA uI

namespace CategoryTheory.Functor

variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (E : D ⥤ A) [E.Faithful]

/-- **Faithful target reflection of an isomorphism.** The abelian source
$D$ is balanced; therefore the same faithful $E$ reflects invertibility of
an actual morphism from its mapped invertibility.

Source: derived here. -/
theorem isIso_of_faithful_map {X Y : D} (f : X ⟶ Y) [IsIso (E.map f)] : IsIso f := by
  letI := Functor.mono_of_mono_map E (inferInstance : Mono (E.map f))
  letI := Functor.epi_of_epi_map E (inferInstance : Epi (E.map f))
  exact isIso_of_mono_of_epi f

variable [E.Additive] [E.PreservesHomology]
variable {I : Type uI} (c : ComplexShape I) (n : I)

/-- **Actual target homology map reader.** For the original complex map
$\phi:K\to L$ in $D$, the native chart gives
$H(E\phi)=t_K\,;E(H\phi)\,;t_L^{-1}$, retaining the original homology maps.

Source: derived here. -/
theorem exactTarget_homologyMap_eq {K L : HomologicalComplex D c} (φ : K ⟶ L) :
    HomologicalComplex.homologyMap ((E.mapHomologicalComplex c).map φ) n =
      ((E.mapHomologicalComplexHomologyIso c n).app K).hom ≫
        E.map (HomologicalComplex.homologyMap φ n) ≫
        ((E.mapHomologicalComplexHomologyIso c n).app L).inv := by
  rw [← E.mapHomologicalComplexHomologyIso_hom_naturality c n φ, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- **Faithful exact target detects homology invertibility.** For an
original complex map $\phi$ in $D$, invertibility of $H(E\phi)$ implies
invertibility of $H(\phi)$, using the actual native target homology charts.

Source: derived here. -/
theorem isIso_homologyMap_of_faithful_exactTarget {K L : HomologicalComplex D c}
    (φ : K ⟶ L) [IsIso (HomologicalComplex.homologyMap ((E.mapHomologicalComplex c).map φ) n)] :
    IsIso (HomologicalComplex.homologyMap φ n) := by
  let eK := (E.mapHomologicalComplexHomologyIso c n).app K
  let eL := (E.mapHomologicalComplexHomologyIso c n).app L
  have h : E.map (HomologicalComplex.homologyMap φ n) = eK.inv ≫
      HomologicalComplex.homologyMap ((E.mapHomologicalComplex c).map φ) n ≫ eL.hom := by
    rw [exactTarget_homologyMap_eq E c n φ]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  letI : IsIso (E.map (HomologicalComplex.homologyMap φ n)) := by
    rw [h]
    infer_instance
  exact isIso_of_faithful_map E _

/-- **Faithful exact target retains zero homology maps.** For every
original complex map $\phi$, the actual mapped homology map is zero exactly
when the original homology map is zero.

Source: derived here. -/
theorem homologyMap_eq_zero_iff_faithful_exactTarget {K L : HomologicalComplex D c}
    (φ : K ⟶ L) :
    HomologicalComplex.homologyMap ((E.mapHomologicalComplex c).map φ) n = 0 ↔
      HomologicalComplex.homologyMap φ n = 0 := by
  rw [exactTarget_homologyMap_eq E c n φ]
  constructor
  · intro h
    apply E.map_injective
    have h' := congrArg (fun f =>
      ((E.mapHomologicalComplexHomologyIso c n).app K).inv ≫ f ≫
        ((E.mapHomologicalComplexHomologyIso c n).app L).hom) h
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id, comp_zero, zero_comp, E.map_zero] using h'
  · intro h
    simp only [h, E.map_zero, comp_zero, zero_comp]

end CategoryTheory.Functor
