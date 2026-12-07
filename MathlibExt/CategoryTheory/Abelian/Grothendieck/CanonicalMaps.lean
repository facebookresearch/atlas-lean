/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Grothendieck.SuppliedComparison

/-!
# Independence of supplied Grothendieck comparison maps

Any two augmentation-compatible injective lifts are natively homotopic.
The ordinary second-page comparison then determines every retained page
map through the native successor homology isomorphisms. Comparisons in
both directions over the identity give an isomorphism of the actual
sequences, and different assignments of resolution models give naturally
isomorphic coefficient functors.
-/

@[expose] public noncomputable section

universe uC uD uE vC vD vE

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Grothendieck.SuppliedModel

variable {C : Type uC} {D : Type uD} {E : Type uE}
  [Category.{vC} C] [Category.{vD} D] [Category.{vE} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  {F : C ⥤ D} [F.Additive] (G : D ⥤ E) [G.Additive]
  {X Y : C} {M : SuppliedModel F X} {N : SuppliedModel F Y} {f : X ⟶ Y}

namespace Hom

/-- The degree-zero augmentation condition gives the full native resolution square. -/
lemma resolutionHom_comm (φ : Hom M N f) :
    M.I.ι ≫ φ.resolutionHom.hom = (CochainComplex.single₀ C).map f ≫ N.I.ι := by
  ext n
  cases n with
  | zero =>
      simpa only [HomologicalComplex.comp_f] using φ.resolutionHom.ι_f_zero_comp_hom_f_zero
  | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 X (n + 1)
        (Nat.succ_ne_zero n)).eq_of_src _ _

/-- The native supplied-resolution theorem gives a homotopy between any two coefficient lifts. -/
def resolutionHomotopy (φ ψ : Hom M N f) :
    Homotopy φ.resolutionHom.hom ψ.resolutionHom.hom :=
  InjectiveResolution.descHomotopy f _ _ φ.resolutionHom_comm ψ.resolutionHom_comm

/-- Any two supplied comparisons over the same coefficient map give the same entire ordinary sequence map. -/
lemma sequenceMap_eq (φ ψ : Hom M N f) : φ.sequenceMap G = ψ.sequenceMap G := by
  apply SpectralSequence.hom_ext_of_start
  apply HomologicalComplex.hom_ext
  rintro ⟨p, q⟩
  apply (cancel_mono (N.secondPageIso G p q).hom).1
  rw [φ.secondPageIso_naturality, ψ.secondPageIso_naturality]

/-- The map of total homology is also independent of both supplied comparison choices. -/
lemma total_homologyMap_eq [PreservesFiniteLimits G]
    (hFG : InjectivesAreOuterAcyclic F G) (φ ψ : Hom M N f) (n : ℕ) :
    HomologicalComplex.homologyMap (φ.totalMap G) n =
      HomologicalComplex.homologyMap (ψ.totalMap G) n := by
  apply (cancel_mono (N.abutmentIso G hFG n).hom).1
  rw [φ.abutmentIso_naturality, ψ.abutmentIso_naturality]

end Hom

/-- Actual native comparisons over the identity identify arbitrary supplied resolution models. -/
def comparisonIso {X : C} (M N : SuppliedModel F X) : M.sequence G ≅ N.sequence G where
  hom := (Hom.choose M N (𝟙 X)).sequenceMap G
  inv := (Hom.choose N M (𝟙 X)).sequenceMap G
  hom_inv_id := by
    apply SpectralSequence.hom_ext_of_start
    apply HomologicalComplex.hom_ext
    rintro ⟨p, q⟩
    apply (cancel_mono (M.secondPageIso G p q).hom).1
    simp only [SpectralSequence.comp_hom, SpectralSequence.id_hom, HomologicalComplex.comp_f,
      HomologicalComplex.id_f, Category.assoc]
    rw [(Hom.choose N M (𝟙 X)).secondPageIso_naturality,
      (Hom.choose M N (𝟙 X)).secondPageIso_naturality]
    simp only [Functor.map_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply SpectralSequence.hom_ext_of_start
    apply HomologicalComplex.hom_ext
    rintro ⟨p, q⟩
    apply (cancel_mono (N.secondPageIso G p q).hom).1
    simp only [SpectralSequence.comp_hom, SpectralSequence.id_hom, HomologicalComplex.comp_f,
      HomologicalComplex.id_f, Category.assoc]
    rw [(Hom.choose M N (𝟙 X)).secondPageIso_naturality,
      (Hom.choose N M (𝟙 X)).secondPageIso_naturality]
    simp only [Functor.map_id, Category.comp_id, Category.id_comp]

/-- The comparison isomorphism has the map of every supplied identity comparison. -/
lemma comparisonIso_hom_eq {X : C} (M N : SuppliedModel F X) (φ : Hom M N (𝟙 X)) :
    (comparisonIso G M N).hom = φ.sequenceMap G :=
  (Hom.choose M N (𝟙 X)).sequenceMap_eq G φ

/-- The model isomorphism is the identity in ordinary second-page coordinates. -/
@[reassoc]
lemma comparisonIso_secondPage {X : C} (M N : SuppliedModel F X) (p q : ℕ) :
    (((comparisonIso G M N).hom).hom 2).f (p, q) ≫ (N.secondPageIso G p q).hom =
      (M.secondPageIso G p q).hom := by
  simpa only [Functor.map_id, Category.comp_id] using
    (Hom.choose M N (𝟙 X)).secondPageIso_naturality G p q

/-- A family of actual resolution models gives the ordinary coefficient functor of sequences. -/
def functorOfModels (models : ∀ X : C, SuppliedModel F X) :
    C ⥤ SpectralSequence E
      (fun r => (ComplexShape.spectralSequenceNat (-r, r - 1)).symm) 2 where
  obj X := (models X).sequence G
  map f := (Hom.choose (models _) (models _) f).sequenceMap G
  map_id X := by
    apply SpectralSequence.hom_ext_of_start
    apply HomologicalComplex.hom_ext
    rintro ⟨p, q⟩
    apply (cancel_mono ((models X).secondPageIso G p q).hom).1
    rw [(Hom.choose (models X) (models X) (𝟙 X)).secondPageIso_naturality]
    simp only [Functor.map_id, SpectralSequence.id_hom, HomologicalComplex.id_f,
      Category.comp_id, Category.id_comp]
  map_comp {X Y Z} f g := by
    apply SpectralSequence.hom_ext_of_start
    apply HomologicalComplex.hom_ext
    rintro ⟨p, q⟩
    apply (cancel_mono ((models Z).secondPageIso G p q).hom).1
    simp only [SpectralSequence.comp_hom, HomologicalComplex.comp_f, Category.assoc]
    rw [(Hom.choose (models X) (models Z) (f ≫ g)).secondPageIso_naturality,
      (Hom.choose (models Y) (models Z) g).secondPageIso_naturality,
      (Hom.choose (models X) (models Y) f).secondPageIso_naturality]
    simp only [Functor.map_comp, Category.assoc]

/-- Different families of supplied models give naturally isomorphic ordinary Grothendieck sequences. -/
def functorOfModelsIso (models models' : ∀ X : C, SuppliedModel F X) :
    functorOfModels G models ≅ functorOfModels G models' :=
  NatIso.ofComponents (fun X => comparisonIso G (models X) (models' X)) (by
    intro X Y f
    apply SpectralSequence.hom_ext_of_start
    apply HomologicalComplex.hom_ext
    rintro ⟨p, q⟩
    apply (cancel_mono ((models' Y).secondPageIso G p q).hom).1
    simp only [functorOfModels, comparisonIso, SpectralSequence.comp_hom,
      HomologicalComplex.comp_f, Category.assoc]
    rw [(Hom.choose (models Y) (models' Y) (𝟙 Y)).secondPageIso_naturality,
      (Hom.choose (models X) (models Y) f).secondPageIso_naturality,
      (Hom.choose (models' X) (models' Y) f).secondPageIso_naturality,
      (Hom.choose (models X) (models' X) (𝟙 X)).secondPageIso_naturality]
    simp only [Functor.map_id, Category.comp_id, Category.id_comp, Category.assoc])

end CategoryTheory.Grothendieck.SuppliedModel
