/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.Homotopy


/-!
# Functoriality of the global NC pullback up to homotopy

Pullback along a composite of prestack maps is homotopic to the composite of the
pullbacks. A composite of lifts is a lift of the composite, and any two lifts give
homotopic pullbacks.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedPullbackFunctorialityNcPullbackCompHomotopic

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedAffineFamilies
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams

universe u

/-- The composite of lifts: whisker `ℓg` along `reindex f`, then compose with `ℓf`. -/
private def liftComp {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) {GX : GlobalNCModel D p NC X}
    {GY : GlobalNCModel D p NC Y} {GZ : GlobalNCModel D p NC Z}
    (ℓg : reindex g ⋙ GZ.closed.diagram ⟶ GY.closed.diagram)
    (ℓf : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram) :
    reindex (f ≫ g) ⋙ GZ.closed.diagram ⟶ GX.closed.diagram :=
  Functor.whiskerLeft (reindex f) ℓg ≫ ℓf

/-- A composite of lifts is a lift of the composite. -/
private theorem liftComp_spec {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) {GX : GlobalNCModel D p NC X}
    {GY : GlobalNCModel D p NC Y} {GZ : GlobalNCModel D p NC Z}
    {ℓg : reindex g ⋙ GZ.closed.diagram ⟶ GY.closed.diagram}
    {ℓf : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram}
    (hg : IsNCPullbackLift g GZ GY ℓg) (hf : IsNCPullbackLift f GY GX ℓf) :
    IsNCPullbackLift (f ≫ g) GZ GX (liftComp f g ℓg ℓf) := by
  unfold IsNCPullbackLift liftComp
  apply NatTrans.ext
  apply funext
  intro j
  have hg' := NatTrans.congr_app hg ((reindex f).obj j)
  have hf' := NatTrans.congr_app hf j
  simp only [NatTrans.comp_app] at hg' hf' ⊢
  calc (Functor.whiskerLeft (reindex (f ≫ g)) GZ.closed.map).app j ≫
          (Functor.whiskerLeft (reindex f) ℓg).app j ≫ ℓf.app j
      = (Functor.whiskerLeft (reindex g) GZ.closed.map).app ((reindex f).obj j) ≫
          ℓg.app ((reindex f).obj j) ≫ ℓf.app j := rfl
    _ = GY.closed.map.app ((reindex f).obj j) ≫ ℓf.app j := by
        rw [← Category.assoc, hg']
    _ = GX.closed.map.app j := hf'

/-- The composite of pullbacks is the pullback of the composite lift. -/
private theorem pullbackOf_comp {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) {GX : GlobalNCModel D p NC X}
    {GY : GlobalNCModel D p NC Y} {GZ : GlobalNCModel D p NC Z}
    (ℓg : reindex g ⋙ GZ.closed.diagram ⟶ GY.closed.diagram)
    (ℓf : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram) :
    ncPullbackOf g GZ GY ℓg ≫ ncPullbackOf f GY GX ℓf
      = ncPullbackOf (f ≫ g) GZ GX (liftComp f g ℓg ℓf) := by
  have hfπ : ∀ t : Families X, ncPullbackOf f GY GX ℓf ≫ limit.π GX.closed.diagram t
      = (Functor.whiskerLeft (reindex f) (limit.cone GY.closed.diagram).π ≫ ℓf).app t := by
    intro t
    simp only [ncPullbackOf, limit.lift_π]
  have hgπ : ∀ s : Families Y, ncPullbackOf g GZ GY ℓg ≫ limit.π GY.closed.diagram s
      = (Functor.whiskerLeft (reindex g) (limit.cone GZ.closed.diagram).π ≫ ℓg).app s := by
    intro s
    simp only [ncPullbackOf, limit.lift_π]
  have hfgπ : ∀ t : Families X,
      ncPullbackOf (f ≫ g) GZ GX (liftComp f g ℓg ℓf) ≫ limit.π GX.closed.diagram t
      = (Functor.whiskerLeft (reindex (f ≫ g)) (limit.cone GZ.closed.diagram).π ≫
        liftComp f g ℓg ℓf).app t := by
    intro t
    simp only [ncPullbackOf, limit.lift_π]
  have w1 : ∀ j : Families X, (Functor.whiskerLeft (reindex f)
      (limit.cone GY.closed.diagram).π).app j
      = limit.π GY.closed.diagram ((reindex f).obj j) := fun j => rfl
  apply limit.hom_ext
  intro j
  rw [Category.assoc, hfπ, NatTrans.comp_app, w1, ← Category.assoc, hgπ, hfgπ,
    NatTrans.comp_app]
  unfold liftComp
  simp only [NatTrans.comp_app, Category.assoc]
  rfl

/-- The difference of two lifts vanishes on the augmentation. -/
private theorem liftDiff_zero {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) {GY : GlobalNCModel D p NC Y}
    {GX : GlobalNCModel D p NC X}
    {ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram}
    (hℓ : IsNCPullbackLift f GY GX ℓ) (hℓ' : IsNCPullbackLift f GY GX ℓ') :
    Functor.whiskerLeft (reindex f) GY.closed.map ≫ (ℓ - ℓ') = 0 := by
  have e1 : Functor.whiskerLeft (reindex f) GY.closed.map ≫ ℓ = GX.closed.map := hℓ
  have e2 : Functor.whiskerLeft (reindex f) GY.closed.map ≫ ℓ' = GX.closed.map := hℓ'
  rw [Preadditive.comp_sub, e1, e2, sub_self]

/-- The pointwise cokernel of the reindexed augmentation. -/
private def cokerDiagram {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) (GY : GlobalNCModel D p NC Y)
    : Families X ⥤ GlobalComplex k where
  obj j := cokernel ((Functor.whiskerLeft (reindex f) GY.closed.map).app j)
  map {j j'} g := cokernel.map _ _
    ((reindex f ⋙ ncDiagram D p NC Y).map g)
    ((reindex f ⋙ GY.closed.diagram).map g)
    (((Functor.whiskerLeft (reindex f) GY.closed.map).naturality g).symm)
  map_id j := by
    simp only [CategoryTheory.Functor.map_id, cokernel.map_id]
  map_comp {j₁ j₂ j₃} g h := by
    apply (cancel_epi (cokernel.π _)).1
    simp only [CategoryTheory.Functor.map_comp, cokernel.π_desc, cokernel.π_desc_assoc,
      Category.assoc]

/-- The projection onto the cokernel diagram. -/
private def cokerNat {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) (GY : GlobalNCModel D p NC Y) :
    reindex f ⋙ GY.closed.diagram ⟶ cokerDiagram f GY where
  app j := cokernel.π ((Functor.whiskerLeft (reindex f) GY.closed.map).app j)
  naturality {_j _j'} _g := (cokernel.π_desc _ _ _).symm

/-- The difference of lifts descends to the cokernel diagram. -/
private def cokerDesc {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) {GY : GlobalNCModel D p NC Y}
    {GX : GlobalNCModel D p NC X}
    (ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram)
    (h : Functor.whiskerLeft (reindex f) GY.closed.map ≫ (ℓ - ℓ') = 0) :
    cokerDiagram f GY ⟶ GX.closed.diagram where
  app j := cokernel.desc _ ((ℓ - ℓ').app j) (NatTrans.congr_app h j)
  naturality {j j'} g := by
    apply (cancel_epi (cokernel.π _)).1
    have he := (ℓ - ℓ').naturality g
    simp only [cokerDiagram] at ⊢
    rw [← Category.assoc, cokernel.π_desc, Category.assoc, cokernel.π_desc,
      ← Category.assoc, cokernel.π_desc]
    exact he

/-- The difference of lifts factors through its cokernel. -/
private theorem liftDiff_factors {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) {GY : GlobalNCModel D p NC Y}
    {GX : GlobalNCModel D p NC X}
    (ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram)
    (h : Functor.whiskerLeft (reindex f) GY.closed.map ≫ (ℓ - ℓ') = 0) :
    ℓ - ℓ' = cokerNat f GY ≫ cokerDesc f ℓ ℓ' h := by
  apply NatTrans.ext
  apply funext
  intro j
  exact (cokernel.π_desc _ _ _).symm

/-- The cokernel diagram is pointwise acyclic. -/
private theorem coker_acyclic {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) (GY : GlobalNCModel D p NC Y) (j : Families X) :
    ((cokerDiagram f GY).obj j).Acyclic := by
  have hmono : Mono ((Functor.whiskerLeft (reindex f) GY.closed.map).app j) :=
    GY.closed.mono ((reindex f).obj j)
  have hqi : QuasiIso ((Functor.whiskerLeft (reindex f) GY.closed.map).app j) :=
    GY.closed.weak ((reindex f).obj j)
  have hS : (ShortComplex.mk ((Functor.whiskerLeft (reindex f) GY.closed.map).app j)
      (cokernel.π _) (cokernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) hmono inferInstance
  exact ShortComplex.ShortExact.acyclic_X₃ hS hqi

/-- The cofiber of an identity is acyclic. -/
private theorem cofiberId_acyclic {k : Type u} [CommRing k] (W : GlobalComplex k) :
    (HomologicalComplex.homotopyCofiber (𝟙 W)).Acyclic := by
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  have hc : Homotopy (𝟙 (HomologicalComplex.homotopyCofiber (𝟙 W))) 0 :=
    CochainComplex.mappingCone.homotopyToZeroOfId W
  have h := hc.homologyMap_eq i
  simpa using h

/-- Every cochain degree has a predecessor. -/
private theorem upRel_exists (j : ℤ) : ∃ i, (ComplexShape.up ℤ).Rel i j :=
  ⟨j - 1, ComplexShape.up_mk _ _ (by omega)⟩

/-- The pointwise cofiber-of-identity diagram over the cokernel diagram. -/
private def coneDiagram {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) (GY : GlobalNCModel D p NC Y) :
    Families X ⥤ GlobalComplex k where
  obj j := HomologicalComplex.homotopyCofiber (𝟙 ((cokerDiagram f GY).obj j))
  map {j j'} g := HomologicalComplex.homotopyCofiber.mapArrowHom _ _ upRel_exists
    (Arrow.homMk' ((cokerDiagram f GY).map g) ((cokerDiagram f GY).map g) (by simp))
  map_id j := by
    simp only [CategoryTheory.Functor.map_id]
    exact HomologicalComplex.homotopyCofiber.mapArrowHom_id _ _
  map_comp {j₁ j₂ j₃} g h := by
    simp only [CategoryTheory.Functor.map_comp]
    rw [← HomologicalComplex.homotopyCofiber.mapArrowHom_comp]
    rfl

/-- The inclusion of the cokernel diagram into its cone diagram. -/
private def coneNat {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) (GY : GlobalNCModel D p NC Y) :
    cokerDiagram f GY ⟶ coneDiagram f GY where
  app j := HomologicalComplex.homotopyCofiber.inr (𝟙 ((cokerDiagram f GY).obj j))
  naturality {_j _j'} _g :=
    (HomologicalComplex.homotopyCofiber.inr_desc _ _ _).symm

/-- The inclusion is levelwise monic. -/
private theorem coneNat_mono {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) (GY : GlobalNCModel D p NC Y) (j : Families X) :
    Mono ((coneNat f GY).app j) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  have hsplit : SplitMono
      (HomologicalComplex.homotopyCofiber.inrX (𝟙 ((cokerDiagram f GY).obj j)) n) :=
    ⟨_, HomologicalComplex.homotopyCofiber.inrX_sndX _ _⟩
  exact hsplit.mono

/-- The inclusion is a levelwise quasi-isomorphism. -/
private theorem coneNat_quasiIso {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) (GY : GlobalNCModel D p NC Y) (j : Families X) :
    QuasiIso ((coneNat f GY).app j) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_exactAt _ _ (coker_acyclic f GY j i)]
  exact cofiberId_acyclic _ i

/-- The descended difference extends along the cone inclusion by fibrancy. -/
private def coneLift {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) {GY : GlobalNCModel D p NC Y}
    {GX : GlobalNCModel D p NC X}
    (ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram)
    (h : Functor.whiskerLeft (reindex f) GY.closed.map ≫ (ℓ - ℓ') = 0) :
    coneDiagram f GY ⟶ GX.closed.diagram :=
  Classical.choose (GX.closed.fibrant _ _ (coneNat f GY)
    (fun j => ⟨coneNat_mono f GY j, coneNat_quasiIso f GY j⟩)
    (cokerDesc f ℓ ℓ' h))

/-- The lift extends the descended difference. -/
private theorem coneLift_spec {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) {GY : GlobalNCModel D p NC Y}
    {GX : GlobalNCModel D p NC X}
    (ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram)
    (h : Functor.whiskerLeft (reindex f) GY.closed.map ≫ (ℓ - ℓ') = 0) :
    coneNat f GY ≫ coneLift f ℓ ℓ' h = cokerDesc f ℓ ℓ' h :=
  Classical.choose_spec (GX.closed.fibrant _ _ (coneNat f GY)
    (fun j => ⟨coneNat_mono f GY j, coneNat_quasiIso f GY j⟩)
    (cokerDesc f ℓ ℓ' h))

/-- The cone inclusion is null-homotopic. -/
private def inrNullHomotopy {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) (GY : GlobalNCModel D p NC Y) (j : Families X) :
    Homotopy ((coneNat f GY).app j) 0 where
  hom i j' :=
    (HomologicalComplex.homotopyCofiber.inrCompHomotopy (𝟙 ((cokerDiagram f GY).obj j))
      upRel_exists).hom i j'
  zero i j' w :=
    (HomologicalComplex.homotopyCofiber.inrCompHomotopy (𝟙 ((cokerDiagram f GY).obj j))
      upRel_exists).zero i j' w
  comm n := by
    have hc := (HomologicalComplex.homotopyCofiber.inrCompHomotopy
      (𝟙 ((cokerDiagram f GY).obj j)) upRel_exists).comm n
    simp only [Category.id_comp] at hc
    exact hc

/-- The descended difference is null-homotopic. -/
private def descNullHomotopy {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) {GY : GlobalNCModel D p NC Y}
    {GX : GlobalNCModel D p NC X}
    (ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram)
    (h : Functor.whiskerLeft (reindex f) GY.closed.map ≫ (ℓ - ℓ') = 0) (j : Families X) :
    Homotopy ((cokerDesc f ℓ ℓ' h).app j) 0 where
  hom i j' := (inrNullHomotopy f GY j).hom i j' ≫ ((coneLift f ℓ ℓ' h).app j).f j'
  zero i j' w := by
    rw [(inrNullHomotopy f GY j).zero i j' w, zero_comp]
  comm n := by
    have hspec := NatTrans.congr_app (coneLift_spec f ℓ ℓ' h) j
    have hcomm := (inrNullHomotopy f GY j).comm n
    simp only [NatTrans.comp_app] at hspec
    rw [← hspec, HomologicalComplex.comp_f, hcomm, dNext_comp_right,
      prevD_comp_right, Preadditive.add_comp, Preadditive.add_comp]
    simp

/-- The descended null-homotopies are natural. -/
private theorem descNull_naturality {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) {GY : GlobalNCModel D p NC Y}
    {GX : GlobalNCModel D p NC X}
    (ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram)
    (h : Functor.whiskerLeft (reindex f) GY.closed.map ≫ (ℓ - ℓ') = 0)
    {j j' : Families X} (g : j ⟶ j') (i n : ℤ) :
    ((cokerDiagram f GY).map g).f i ≫ (descNullHomotopy f ℓ ℓ' h j').hom i n =
    (descNullHomotopy f ℓ ℓ' h j).hom i n ≫ (GX.closed.diagram.map g).f n := by
  have hhom : ∀ (t : Families X) (a b : ℤ),
      (descNullHomotopy f ℓ ℓ' h t).hom a b =
        (inrNullHomotopy f GY t).hom a b ≫ ((coneLift f ℓ ℓ' h).app t).f b :=
    fun t a b => rfl
  have hhom2 : ∀ (t : Families X) (a b : ℤ),
      (inrNullHomotopy f GY t).hom a b =
        (HomologicalComplex.homotopyCofiber.inrCompHomotopy (𝟙 ((cokerDiagram f GY).obj t))
          upRel_exists).hom a b := fun t a b => rfl
  have eNat : ((coneDiagram f GY).map g).f n ≫ ((coneLift f ℓ ℓ' h).app j').f n =
      ((coneLift f ℓ ℓ' h).app j).f n ≫ (GX.closed.diagram.map g).f n := by
    have hE := (coneLift f ℓ ℓ' h).naturality g
    have hEf := congrArg (fun m => HomologicalComplex.Hom.f m n) hE
    simpa only [HomologicalComplex.comp_f] using hEf
  have hmain : ((cokerDiagram f GY).map g).f i ≫ (inrNullHomotopy f GY j').hom i n =
      (inrNullHomotopy f GY j).hom i n ≫ ((coneDiagram f GY).map g).f n := by
    rw [hhom2, hhom2]
    by_cases r : (ComplexShape.up ℤ).Rel n i
    · rw [HomologicalComplex.homotopyCofiber.inrCompHomotopy_hom _ _ _ _ r,
        HomologicalComplex.homotopyCofiber.inrCompHomotopy_hom _ _ _ _ r]
      simp only [coneDiagram]
      unfold HomologicalComplex.homotopyCofiber.mapArrowHom
      rw [HomologicalComplex.homotopyCofiber.inlX_desc_f]
      simp only [Homotopy.trans_hom, Homotopy.ofEq_hom, Homotopy.compLeft_hom,
        Arrow.homMk'_left]
      rw [HomologicalComplex.homotopyCofiber.inrCompHomotopy_hom _ _ _ _ r]
      simp
    · rw [HomologicalComplex.homotopyCofiber.inrCompHomotopy_hom_eq_zero _ _ _ _ r,
        HomologicalComplex.homotopyCofiber.inrCompHomotopy_hom_eq_zero _ _ _ _ r,
        comp_zero, zero_comp]
  rw [hhom, hhom, Category.assoc, ← eNat, ← Category.assoc, ← Category.assoc, hmain]

/-- Middle legs from the source complex into the cokernel diagram. -/
private def midLegs {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) (GY : GlobalNCModel D p NC Y) (t : Families X) :
    ncComplex GY ⟶ (cokerDiagram f GY).obj t :=
  limit.π GY.closed.diagram ((reindex f).obj t) ≫ (cokerNat f GY).app t

/-- The middle legs are natural. -/
private theorem midNat {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) (GY : GlobalNCModel D p NC Y) {t t' : Families X}
    (g : t ⟶ t') :
    midLegs f GY t ≫ (cokerDiagram f GY).map g = midLegs f GY t' := by
  have h1 : ∀ {t t' : Families X} (g : t ⟶ t'),
      limit.π GY.closed.diagram ((reindex f).obj t) ≫
        (reindex f ⋙ GY.closed.diagram).map g =
        limit.π GY.closed.diagram ((reindex f).obj t') := by
    intro t t' g
    exact limit.w GY.closed.diagram ((reindex f).map g)
  unfold midLegs
  rw [Category.assoc, ← (cokerNat f GY).naturality g, ← Category.assoc, h1]

/-- The middle legs are natural, degreewise. -/
private theorem midNat_f {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) (GY : GlobalNCModel D p NC Y) {t t' : Families X}
    (g : t ⟶ t') (i : ℤ) :
    (midLegs f GY t).f i ≫ ((cokerDiagram f GY).map g).f i = (midLegs f GY t').f i := by
  have hmn := midNat f GY g
  have hmnf := congrArg (fun m => HomologicalComplex.Hom.f m i) hmn
  simpa only [HomologicalComplex.comp_f] using hmnf

/-- The evaluation map of a composite is the degree map. -/
private theorem compEval_map {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X : Prestack k} (GX : GlobalNCModel D p NC X) {t t' : Families X} (g : t ⟶ t')
    (j : ℤ) :
    (GX.closed.diagram ⋙ HomologicalComplex.eval (ModuleCat.{u + 1} k)
      (ComplexShape.up ℤ) j).map g = (GX.closed.diagram.map g).f j :=
  rfl

/-- The cone assembling the null-homotopy legs at fixed degrees. -/
private def legsCone {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) {GY : GlobalNCModel D p NC Y}
    {GX : GlobalNCModel D p NC X}
    (ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram)
    (h : Functor.whiskerLeft (reindex f) GY.closed.map ≫ (ℓ - ℓ') = 0) (i j : ℤ) :
    Cone (GX.closed.diagram ⋙ HomologicalComplex.eval (ModuleCat.{u + 1} k)
      (ComplexShape.up ℤ) j) where
  pt := (ncComplex GY).X i
  π :=
    { app t := (midLegs f GY t).f i ≫ (descNullHomotopy f ℓ ℓ' h t).hom i j
      naturality := fun {t t'} g => by
        have hknat := descNull_naturality f ℓ ℓ' h g i j
        have hmid := midNat_f f GY g i
        simp only [CategoryTheory.Functor.const_obj_map] at ⊢
        symm
        rw [compEval_map, Category.assoc, ← hknat, ← Category.assoc, hmid]
        exact (Category.id_comp _).symm }

/-- The cone for the difference of two pullbacks. -/
private def diffCone {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) {GY : GlobalNCModel D p NC Y}
    {GX : GlobalNCModel D p NC X}
    (ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram) :
    Cone GX.closed.diagram where
  pt := ncComplex GY
  π := Functor.whiskerLeft (reindex f) (limit.cone GY.closed.diagram).π ≫ (ℓ - ℓ')

/-- The difference of pullbacks is the limit map of the difference cone. -/
private theorem diffPullback_eq {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) {GY : GlobalNCModel D p NC Y}
    {GX : GlobalNCModel D p NC X}
    (ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram) :
    ncPullbackOf f GY GX ℓ - ncPullbackOf f GY GX ℓ' =
      limit.lift GX.closed.diagram (diffCone f ℓ ℓ') := by
  have hfπ : ∀ t : Families X, ncPullbackOf f GY GX ℓ ≫ limit.π GX.closed.diagram t
      = (Functor.whiskerLeft (reindex f) (limit.cone GY.closed.diagram).π ≫ ℓ).app t := by
    intro t
    simp only [ncPullbackOf, limit.lift_π]
  have hfπ' : ∀ t : Families X, ncPullbackOf f GY GX ℓ' ≫ limit.π GX.closed.diagram t
      = (Functor.whiskerLeft (reindex f) (limit.cone GY.closed.diagram).π ≫ ℓ').app t := by
    intro t
    simp only [ncPullbackOf, limit.lift_π]
  have hsub : ∀ t : Families X, (ℓ - ℓ').app t = ℓ.app t - ℓ'.app t := fun t => rfl
  apply limit.hom_ext
  intro t
  rw [Preadditive.sub_comp, hfπ, hfπ', limit.lift_π]
  simp only [NatTrans.comp_app, diffCone]
  rw [← Preadditive.comp_sub, hsub]

/-- Null-homotopy data for the difference map, via the pointwise limit. -/
private def limHom {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) {GY : GlobalNCModel D p NC Y}
    {GX : GlobalNCModel D p NC X}
    (ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram)
    (h : Functor.whiskerLeft (reindex f) GY.closed.map ≫ (ℓ - ℓ') = 0) (i j : ℤ)
    (_r : (ComplexShape.up ℤ).Rel j i) : (ncComplex GY).X i ⟶ (ncComplex GX).X j :=
  limit.lift _ (legsCone f ℓ ℓ' h i j) ≫
    (preservesLimitIso (HomologicalComplex.eval (ModuleCat.{u + 1} k) (ComplexShape.up ℤ) j)
      GX.closed.diagram).inv

/-- The middle-plus-desc legs give the difference legs. -/
private theorem midDesc_eq {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) {GY : GlobalNCModel D p NC Y}
    {GX : GlobalNCModel D p NC X}
    (ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram)
    (h : Functor.whiskerLeft (reindex f) GY.closed.map ≫ (ℓ - ℓ') = 0) (t : Families X) :
    midLegs f GY t ≫ (cokerDesc f ℓ ℓ' h).app t =
    (Functor.whiskerLeft (reindex f) (limit.cone GY.closed.diagram).π ≫ (ℓ - ℓ')).app t := by
  have hfactor := NatTrans.congr_app (liftDiff_factors f ℓ ℓ' h) t
  unfold midLegs
  simp only [NatTrans.comp_app] at hfactor ⊢
  rw [Category.assoc, ← hfactor]
  rfl

/-- The null-homotopic map from the limit data is the difference map. -/
private theorem limHom_eq {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) {GY : GlobalNCModel D p NC Y}
    {GX : GlobalNCModel D p NC X}
    (ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram)
    (h : Functor.whiskerLeft (reindex f) GY.closed.map ≫ (ℓ - ℓ') = 0) :
    Homotopy.nullHomotopicMap' (limHom f ℓ ℓ' h) =
      limit.lift GX.closed.diagram (diffCone f ℓ ℓ') := by
  apply HomologicalComplex.hom_ext
  intro n
  have r10 : (ComplexShape.up ℤ).Rel n (n + 1) := ComplexShape.up_mk _ _ rfl
  have r21 : (ComplexShape.up ℤ).Rel (n - 1) n := ComplexShape.up_mk _ _ (by omega)
  rw [Homotopy.nullHomotopicMap'_f r21 r10]
  have hΦπ : ∀ (m : ℤ) (s : Families X),
      (preservesLimitIso (HomologicalComplex.eval (ModuleCat.{u + 1} k)
        (ComplexShape.up ℤ) m) GX.closed.diagram).hom ≫ limit.π _ s =
      (limit.π GX.closed.diagram s).f m :=
    fun m s => preservesLimitIso_hom_π _ _ _
  have hlimΦ : ∀ (a b : ℤ) (r : (ComplexShape.up ℤ).Rel b a),
      limHom f ℓ ℓ' h a b r ≫
        (preservesLimitIso (HomologicalComplex.eval (ModuleCat.{u + 1} k)
          (ComplexShape.up ℤ) b) GX.closed.diagram).hom =
      limit.lift _ (legsCone f ℓ ℓ' h a b) := by
    intro a b r
    unfold limHom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hlimπ : ∀ (a b : ℤ) (r : (ComplexShape.up ℤ).Rel b a) (s : Families X),
      limHom f ℓ ℓ' h a b r ≫
        (preservesLimitIso (HomologicalComplex.eval (ModuleCat.{u + 1} k)
          (ComplexShape.up ℤ) b) GX.closed.diagram).hom ≫ limit.π _ s =
      (midLegs f GY s).f a ≫ (descNullHomotopy f ℓ ℓ' h s).hom a b := by
    intro a b r s
    rw [← Category.assoc, hlimΦ, limit.lift_π]
    rfl
  have hnull : ∀ s : Families X,
      Homotopy.nullHomotopicMap (descNullHomotopy f ℓ ℓ' h s).hom =
        (cokerDesc f ℓ ℓ' h).app s := by
    intro s
    have hsub := Homotopy.sub_eq_nullHomotopicMap (descNullHomotopy f ℓ ℓ' h s)
    simpa using hsub.symm
  have key : (((ncComplex GY).d n (n + 1) ≫ limHom f ℓ ℓ' h (n + 1) n r10 +
      limHom f ℓ ℓ' h n (n - 1) r21 ≫ (ncComplex GX).d (n - 1) n) ≫
      (preservesLimitIso (HomologicalComplex.eval (ModuleCat.{u + 1} k)
        (ComplexShape.up ℤ) n) GX.closed.diagram).hom) =
      ((limit.lift GX.closed.diagram (diffCone f ℓ ℓ')).f n ≫
      (preservesLimitIso (HomologicalComplex.eval (ModuleCat.{u + 1} k)
        (ComplexShape.up ℤ) n) GX.closed.diagram).hom) := by
    apply limit.hom_ext
    intro t
    have eT1 : (ncComplex GY).d n (n + 1) ≫ limHom f ℓ ℓ' h (n + 1) n r10 ≫
        (preservesLimitIso (HomologicalComplex.eval (ModuleCat.{u + 1} k)
          (ComplexShape.up ℤ) n) GX.closed.diagram).hom ≫ limit.π _ t =
        (midLegs f GY t).f n ≫ ((cokerDiagram f GY).obj t).d n (n + 1) ≫
        (descNullHomotopy f ℓ ℓ' h t).hom (n + 1) n := by
      simp only [hlimπ, ← Category.assoc, ← HomologicalComplex.Hom.comm]
    have eT2 : limHom f ℓ ℓ' h n (n - 1) r21 ≫ (ncComplex GX).d (n - 1) n ≫
        (preservesLimitIso (HomologicalComplex.eval (ModuleCat.{u + 1} k)
          (ComplexShape.up ℤ) n) GX.closed.diagram).hom ≫ limit.π _ t =
        (midLegs f GY t).f n ≫ (descNullHomotopy f ℓ ℓ' h t).hom n (n - 1) ≫
        ((GX.closed.diagram.obj t).d (n - 1) n) := by
      rw [hΦπ, ← HomologicalComplex.Hom.comm, ← hΦπ, ← Category.assoc, hlimπ,
        Category.assoc]
    have hX : ((cokerDiagram f GY).obj t).d n (n + 1) ≫
        (descNullHomotopy f ℓ ℓ' h t).hom (n + 1) n +
        (descNullHomotopy f ℓ ℓ' h t).hom n (n - 1) ≫
        (GX.closed.diagram.obj t).d (n - 1) n =
        ((cokerDesc f ℓ ℓ' h).app t).f n := by
      have hnullt := hnull t
      have hcomp := congrArg (fun m => HomologicalComplex.Hom.f m n) hnullt
      simpa only [Homotopy.nullHomotopicMap_f r21 r10] using hcomp
    rw [Preadditive.add_comp, Preadditive.add_comp]
    simp only [Category.assoc]
    rw [eT1, eT2, ← Preadditive.comp_add, hX, ← HomologicalComplex.comp_f, midDesc_eq,
      hΦπ, ← HomologicalComplex.comp_f, limit.lift_π]
    rfl
  have hkey := congrArg (· ≫ (preservesLimitIso (HomologicalComplex.eval (ModuleCat.{u + 1} k)
    (ComplexShape.up ℤ) n) GX.closed.diagram).inv) key
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hkey

/-- Any two lifts give homotopic pullbacks. -/
private theorem pullbackOf_homotopic {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}
    {D : AffineDRSystem Q} {p : ℕ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)}
    {X Y : Prestack k} (f : X ⟶ Y) {GY : GlobalNCModel D p NC Y}
    {GX : GlobalNCModel D p NC X}
    {ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram}
    (hℓ : IsNCPullbackLift f GY GX ℓ) (hℓ' : IsNCPullbackLift f GY GX ℓ') :
    Nonempty (Homotopy (ncPullbackOf f GY GX ℓ) (ncPullbackOf f GY GX ℓ')) := by
  have hz := liftDiff_zero f hℓ hℓ'
  have hlim : Homotopy (limit.lift GX.closed.diagram (diffCone f ℓ ℓ')) 0 :=
    (Homotopy.ofEq (limHom_eq f ℓ ℓ' hz).symm).trans
      (Homotopy.nullHomotopy' (limHom f ℓ ℓ' hz))
  have hdiff : Homotopy (ncPullbackOf f GY GX ℓ - ncPullbackOf f GY GX ℓ') 0 :=
    (Homotopy.ofEq (diffPullback_eq f ℓ ℓ')).trans hlim
  exact ⟨Homotopy.equivSubZero.symm hdiff⟩

variable {k : Type u} [CommRing k]

section NC

variable {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q} {p : ℕ}
  {NC : NegativeCyclicDiagram D.functor (p : ℤ)}

/-- Pullback along a composite is homotopic to the composite of the pullbacks. -/
public theorem ncPullback_comp_homotopic {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (GX : GlobalNCModel D p NC X) (GY : GlobalNCModel D p NC Y) (GZ : GlobalNCModel D p NC Z) :
    Nonempty (Homotopy (ncPullback (f ≫ g) GZ GX) (ncPullback g GZ GY ≫ ncPullback f GY GX)) := by
  have hfg := ncPullbackLift_spec (f ≫ g) GZ GX
  have hg := ncPullbackLift_spec g GZ GY
  have hf := ncPullbackLift_spec f GY GX
  have hcomp := liftComp_spec f g hg hf
  have hhom := pullbackOf_homotopic (f ≫ g) hfg hcomp
  simp only [ncPullback_eq_ncPullbackOf] at ⊢
  rw [pullbackOf_comp] at ⊢
  exact hhom

/-- Let `f : X ⟶ Y` be a map of prestacks over a commutative ring `k`. Fix an algebra replacement
functor `Q`, an affine de Rham system `D` over `Q`, a weight `p : ℕ`, and a negative-cyclic diagram
`NC` of weight `p` for `D`. Both global models `GY` and `GX` use the same `D` and `NC`, with fixed
injectively fibrant replacements of the resulting cochain diagrams on the affine families of
`Y` and `X`.

Let `ℓ` and `ℓ'` be natural transformations from the reindexed replacement on `Y` to the
replacement on `X`. For each lift, the reindexed augmentation of `GY` followed by the lift
must equal the augmentation of `GX` (`IsNCPullbackLift`). Then the induced maps of limits
`ncPullbackOf f GY GX ℓ` and `ncPullbackOf f GY GX ℓ'`, both cochain maps from `ncComplex GY`
to `ncComplex GX`, are cochain homotopic.

The proof is ATLAS’s existing lift-independence argument for `ncPullback_comp_homotopic`. -/
public theorem
    _root_.WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted.ncPullbackOf_homotopic
    {X Y : Prestack k} (f : X ⟶ Y)
    (GY : GlobalNCModel D p NC Y) (GX : GlobalNCModel D p NC X)
    {ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram}
    (hℓ : IsNCPullbackLift f GY GX ℓ) (hℓ' : IsNCPullbackLift f GY GX ℓ') :
    Nonempty (Homotopy (ncPullbackOf f GY GX ℓ) (ncPullbackOf f GY GX ℓ')) :=
  pullbackOf_homotopic f hℓ hℓ'

end NC

end MathlibExt.AlgebraicGeometry.DerivedPullbackFunctorialityNcPullbackCompHomotopic

namespace WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedAffineFamilies
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams

universe u

variable {k : Type u} [CommRing k]

section NC

variable {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q} {p : ℕ}
  {NC : NegativeCyclicDiagram D.functor (p : ℤ)}

/-- Two lifts give cochain-homotopic global NC pullbacks. -/
public theorem ncPullbackOf_homotopic {X Y : Prestack k} (f : X ⟶ Y)
    (GY : GlobalNCModel D p NC Y) (GX : GlobalNCModel D p NC X)
    {ℓ ℓ' : reindex f ⋙ GY.closed.diagram ⟶ GX.closed.diagram}
    (hℓ : IsNCPullbackLift f GY GX ℓ) (hℓ' : IsNCPullbackLift f GY GX ℓ') :
    Nonempty (Homotopy (ncPullbackOf f GY GX ℓ) (ncPullbackOf f GY GX ℓ')) :=
  open MathlibExt.AlgebraicGeometry.DerivedPullbackFunctorialityNcPullbackCompHomotopic in
  pullbackOf_homotopic f hℓ hℓ'

end NC

end WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted
