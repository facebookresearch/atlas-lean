/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.SBI
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.CyclicWorkingHeight

/-!
# Cyclic SBI presentations at an independent carrier height

The native carrier lift is applied to both directions of the cyclic bicomplex.
Its first-two-column inclusion and cokernel remain the actual partial-total
short exact sequence. The canonical period-two column isomorphism gives the
tail comparison and hence the existing Connes SBI presentation.

Nonunital algebra maps between independent carrier universes induce morphisms
of these presentations. The periodicity, inclusion and connecting maps are
the maps derived by ConnesSBIPresentation; their signs and degree shifts are
retained. No unitality or homology-comparison assumption is used here.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂

universe u v t w

namespace ModuleCat.Algebra.Hochschild.NonUnital

variable (k : Type u) [CommRing k] (A : Type v) [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]

/-- The actual cyclic bicomplex lifted to the common carrier height max(u,v,t). -/
abbrev cyclicBicomplexAtHeight :
    HomologicalComplex₂ (ModuleCat.{max u v t} k) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (((ModuleCat.uliftFunctor.{max u v t, max u v} k).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (cyclicBicomplex k A)

/-- Period-two outer restriction is the native lift of the canonical cyclic column comparison. -/
def cyclicOuterTailTwoIsoAtHeight :
    (cyclicBicomplexAtHeight.{u, v, t} k A).restriction (_root_.partialTotalOuterEmbedding 2) ≅
      cyclicBicomplexAtHeight.{u, v, t} k A :=
  (((ModuleCat.uliftFunctor.{max u v t, max u v} k).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).mapIso
      (cyclicOuterTailTwoIso k A)

@[simp]
theorem cyclic_outer_tail_iso_at_height_hom_f_f (p q : ℕ) :
    ((cyclicOuterTailTwoIsoAtHeight.{u, v, t} k A).hom.f p).f q =
      𝟙 (((cyclicBicomplexAtHeight.{u, v, t} k A).X p).X q) := by
  change (ModuleCat.uliftFunctor.{max u v t, max u v} k).map
    (((cyclicOuterTailTwoIso k A).hom.f p).f q) = _
  rw [cyclicOuterTailTwoIso_hom_f_f]
  exact (ModuleCat.uliftFunctor.{max u v t, max u v} k).map_id _

/-- The lifted cyclic cokernel tail is the actual full total extended by two degrees. -/
def cyclicTwoColumnTailNatIsoAtHeight :
    cokernel ((cyclicBicomplexAtHeight.{u, v, t} k A).partialTotalι 1) ≅
      ((cyclicBicomplexAtHeight.{u, v, t} k A).total (ComplexShape.down ℕ)).extend
        (_root_.partialTotalOuterEmbedding 2) :=
  firstTwoColumnCokernelTailIso (cyclicBicomplexAtHeight.{u, v, t} k A) ≪≫
    ((_root_.partialTotalOuterEmbedding 2).extendFunctor
      (ModuleCat.{max u v t} k)).mapIso
        ((totalFunctor (ModuleCat.{max u v t} k) (ComplexShape.down ℕ)
          (ComplexShape.down ℕ) (ComplexShape.down ℕ)).mapIso
            (cyclicOuterTailTwoIsoAtHeight.{u, v, t} k A))

/-- The integer-indexed cyclic tail comparison retains the native even translation by two. -/
def cyclicTwoColumnTailIsoAtHeight :
    (cokernel ((cyclicBicomplexAtHeight.{u, v, t} k A).partialTotalι 1)).extend
        (ComplexShape.embeddingDownNatToIntShift 0) ≅
      ((cyclicBicomplexAtHeight.{u, v, t} k A).total (ComplexShape.down ℕ)).extend
        (ComplexShape.embeddingDownNatToIntShift 2) :=
  ((ComplexShape.embeddingDownNatToIntShift 0).extendFunctor
      (ModuleCat.{max u v t} k)).mapIso (cyclicTwoColumnTailNatIsoAtHeight.{u, v, t} k A) ≪≫
    HomologicalComplex.extendNatAddIntIso
      ((cyclicBicomplexAtHeight.{u, v, t} k A).total (ComplexShape.down ℕ)) 2

/-- The canonical SBI presentation of the lifted cyclic bicomplex uses its actual two columns. -/
def cyclicConnesSBIPresentationAtHeight :
    ConnesSBIPresentation (A := ModuleCat.{max u v t} k) where
  ordinary := (cyclicBicomplexAtHeight.{u, v, t} k A).partialTotal 1
  shortComplex := (cyclicBicomplexAtHeight.{u, v, t} k A).partialTotalCokernelShortComplex 1
  shortExact := (cyclicBicomplexAtHeight.{u, v, t} k A).partialTotalCokernelShortExact 1
  ordinaryComparison := 𝟙 _
  ordinaryComparisonQuasiIso := inferInstance
  tailIso := cyclicTwoColumnTailIsoAtHeight.{u, v, t} k A

/-- The lifted I, S and B maps are the maps of the existing native SBI presentation. -/
abbrev cyclicSBIDiagramAtHeight : NatSBIDiagram (A := ModuleCat.{max u v t} k) :=
  (cyclicConnesSBIPresentationAtHeight.{u, v, t} k A).sbiDiagram

/-- Exactness of the lifted cyclic SBI sequence comes from its actual short exact presentation. -/
theorem cyclic_sbi_at_height_exact : (cyclicSBIDiagramAtHeight.{u, v, t} k A).Exact :=
  (cyclicConnesSBIPresentationAtHeight.{u, v, t} k A).sbiDiagram_exact

section Maps

variable {B : Type w} [NonUnitalRing B] [Module k B]
  [IsScalarTower k B B] [SMulCommClass k B B]

private theorem tail_nat_square
    (ψ : cyclicBicomplexAtHeight.{u, v, max u v w t} k A ⟶
      cyclicBicomplexAtHeight.{u, w, max u v w t} k B)
    (hψ : HomologicalComplex.restrictionMap ψ (_root_.partialTotalOuterEmbedding 2) ≫
        (cyclicOuterTailTwoIsoAtHeight.{u, w, max u v w t} k B).hom =
      (cyclicOuterTailTwoIsoAtHeight.{u, v, max u v w t} k A).hom ≫ ψ) :
    partialTotalCokernelMap ψ 1 ≫ (cyclicTwoColumnTailNatIsoAtHeight.{u, w, max u v w t} k B).hom =
      (cyclicTwoColumnTailNatIsoAtHeight.{u, v, max u v w t} k A).hom ≫
        HomologicalComplex.extendMap (HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ))
          (_root_.partialTotalOuterEmbedding 2) := by
  let C := ModuleCat.{max u v w t} k
  let R := cyclicBicomplexAtHeight.{u, v, max u v w t} k A
  let T := cyclicBicomplexAtHeight.{u, w, max u v w t} k B
  let F := totalFunctor C (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
  let e : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℕ) :=
    _root_.partialTotalOuterEmbedding 2
  let ψTail := HomologicalComplex.restrictionMap ψ e
  let aR := firstTwoColumnCokernelTailIso R
  let aT := firstTwoColumnCokernelTailIso T
  let pR := F.mapIso (cyclicOuterTailTwoIsoAtHeight.{u, v, max u v w t} k A)
  let pT := F.mapIso (cyclicOuterTailTwoIsoAtHeight.{u, w, max u v w t} k B)
  let bR := (e.extendFunctor C).mapIso pR
  let bT := (e.extendFunctor C).mapIso pT
  have ha : partialTotalCokernelMap ψ 1 ≫ aT.hom =
      aR.hom ≫ HomologicalComplex.extendMap (F.map ψTail) e :=
    firstTwoColumnCokernelTailIso_hom_naturality ψ
  have hp : F.map ψTail ≫ pT.hom = pR.hom ≫ F.map ψ := by
    change F.map ψTail ≫ F.map _ = F.map _ ≫ F.map ψ
    rw [← F.map_comp, ← F.map_comp, hψ]
  have hb : HomologicalComplex.extendMap (F.map ψTail) e ≫ bT.hom =
      bR.hom ≫ HomologicalComplex.extendMap (F.map ψ) e := by
    change HomologicalComplex.extendMap (F.map ψTail) e ≫ HomologicalComplex.extendMap pT.hom e =
      HomologicalComplex.extendMap pR.hom e ≫ HomologicalComplex.extendMap (F.map ψ) e
    rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp, hp]
  change partialTotalCokernelMap ψ 1 ≫ (aT.hom ≫ bT.hom) =
    (aR.hom ≫ bR.hom) ≫ HomologicalComplex.extendMap (F.map ψ) e
  rw [← Category.assoc, ha, Category.assoc, hb, ← Category.assoc]

private theorem tail_int_square
    (ψ : cyclicBicomplexAtHeight.{u, v, max u v w t} k A ⟶
      cyclicBicomplexAtHeight.{u, w, max u v w t} k B)
    (hψ : HomologicalComplex.restrictionMap ψ (_root_.partialTotalOuterEmbedding 2) ≫
        (cyclicOuterTailTwoIsoAtHeight.{u, w, max u v w t} k B).hom =
      (cyclicOuterTailTwoIsoAtHeight.{u, v, max u v w t} k A).hom ≫ ψ) :
    HomologicalComplex.extendMap (partialTotalCokernelMap ψ 1)
        (ComplexShape.embeddingDownNatToIntShift 0) ≫
        (cyclicTwoColumnTailIsoAtHeight.{u, w, max u v w t} k B).hom =
      (cyclicTwoColumnTailIsoAtHeight.{u, v, max u v w t} k A).hom ≫
        HomologicalComplex.extendMap (HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ))
          (ComplexShape.embeddingDownNatToIntShift 2) := by
  let C := ModuleCat.{max u v w t} k
  let e₀ := ComplexShape.embeddingDownNatToIntShift 0
  let e₂ := ComplexShape.embeddingDownNatToIntShift 2
  let e : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℕ) :=
    _root_.partialTotalOuterEmbedding 2
  let f := HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ)
  let q := partialTotalCokernelMap ψ 1
  let aR := (e₀.extendFunctor C).mapIso (cyclicTwoColumnTailNatIsoAtHeight.{u, v, max u v w t} k A)
  let aT := (e₀.extendFunctor C).mapIso (cyclicTwoColumnTailNatIsoAtHeight.{u, w, max u v w t} k B)
  let bR := HomologicalComplex.extendNatAddIntIso
    ((cyclicBicomplexAtHeight.{u, v, max u v w t} k A).total (ComplexShape.down ℕ)) 2
  let bT := HomologicalComplex.extendNatAddIntIso
    ((cyclicBicomplexAtHeight.{u, w, max u v w t} k B).total (ComplexShape.down ℕ)) 2
  have ha : HomologicalComplex.extendMap q e₀ ≫ aT.hom =
      aR.hom ≫ HomologicalComplex.extendMap (HomologicalComplex.extendMap f e) e₀ := by
    change HomologicalComplex.extendMap q e₀ ≫ HomologicalComplex.extendMap _ e₀ =
      HomologicalComplex.extendMap _ e₀ ≫ HomologicalComplex.extendMap _ e₀
    rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
      tail_nat_square k A ψ hψ]
  have hb : HomologicalComplex.extendMap (HomologicalComplex.extendMap f e) e₀ ≫ bT.hom =
      bR.hom ≫ HomologicalComplex.extendMap f e₂ :=
    HomologicalComplex.extendNatAddIntIso_hom_naturality f 2
  change HomologicalComplex.extendMap q e₀ ≫ (aT.hom ≫ bT.hom) =
    (aR.hom ≫ bR.hom) ≫ HomologicalComplex.extendMap f e₂
  rw [← Category.assoc, ha, Category.assoc, hb, ← Category.assoc]

/-- A period-compatible cyclic bicomplex map induces the actual two-column SBI presentation map. -/
def cyclicSBIPresentationHomAtHeight
    (ψ : cyclicBicomplexAtHeight.{u, v, max u v w t} k A ⟶
      cyclicBicomplexAtHeight.{u, w, max u v w t} k B)
    (hψ : HomologicalComplex.restrictionMap ψ (_root_.partialTotalOuterEmbedding 2) ≫
        (cyclicOuterTailTwoIsoAtHeight.{u, w, max u v w t} k B).hom =
      (cyclicOuterTailTwoIsoAtHeight.{u, v, max u v w t} k A).hom ≫ ψ) :
    cyclicConnesSBIPresentationAtHeight.{u, v, max u v w t} k A ⟶
      cyclicConnesSBIPresentationAtHeight.{u, w, max u v w t} k B where
  ordinaryMap := (cyclicBicomplexAtHeight.{u, v, max u v w t} k A).partialTotalHom ψ 1
  shortMap := partialTotalCokernelShortComplexMap ψ 1
  ordinaryComparison_naturality := by rw [Category.comp_id, Category.id_comp]
  tailIso_naturality := tail_int_square k A ψ hψ

/-- Nonunital coefficient maps preserve the canonical period-two column comparison. -/
theorem cyclic_map_at_height_period_naturality (f : A →ₙₐ[k] B) :
    HomologicalComplex.restrictionMap (cyclicBicomplexMapAtHeight.{u, v, w, t} f)
        (_root_.partialTotalOuterEmbedding 2) ≫
        (cyclicOuterTailTwoIsoAtHeight.{u, w, max u v w t} k B).hom =
      (cyclicOuterTailTwoIsoAtHeight.{u, v, max u v w t} k A).hom ≫
        cyclicBicomplexMapAtHeight.{u, v, w, t} f := by
  apply HomologicalComplex.hom_ext
  intro p
  apply HomologicalComplex.hom_ext
  intro q
  change ((cyclicBicomplexMapAtHeight.{u, v, w, t} f).f (p + 2)).f q ≫ _ =
    _ ≫ ((cyclicBicomplexMapAtHeight.{u, v, w, t} f).f p).f q
  rw [cyclic_outer_tail_iso_at_height_hom_f_f, cyclic_outer_tail_iso_at_height_hom_f_f,
    Category.comp_id, Category.id_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  exact (cyclicBicomplexMapAtHeight_f_f_up f (p + 2) q x).trans
    (cyclicBicomplexMapAtHeight_f_f_up f p q x).symm

/-- Independent-world nonunital algebra maps give morphisms of the actual
 lifted SBI presentations. -/
def cyclicSBIPresentationMapAtHeight (f : A →ₙₐ[k] B) :
    cyclicConnesSBIPresentationAtHeight.{u, v, max u v w t} k A ⟶
      cyclicConnesSBIPresentationAtHeight.{u, w, max u v w t} k B :=
  cyclicSBIPresentationHomAtHeight.{u, v, t, w} k A
    (cyclicBicomplexMapAtHeight.{u, v, w, t} f)
    (cyclic_map_at_height_period_naturality.{u, v, t, w} k A f)

/-- The native I/S/B diagram morphism associated to an independent-world coefficient map. -/
def cyclicSBIDiagramMapAtHeight (f : A →ₙₐ[k] B) :
    cyclicSBIDiagramAtHeight.{u, v, max u v w t} k A ⟶
      cyclicSBIDiagramAtHeight.{u, w, max u v w t} k B :=
  (cyclicSBIPresentationMapAtHeight.{u, v, t, w} k A f).toSBIHom

section Composition

universe z

variable {D : Type z} [NonUnitalRing D] [Module k D]
  [IsScalarTower k D D] [SMulCommClass k D D]

/-- The actual common-height cyclic bicomplex maps preserve nonunital algebra-map composition. -/
theorem cyclic_bicomplex_map_at_height_comp (f : A →ₙₐ[k] B) (g : B →ₙₐ[k] D) :
    cyclicBicomplexMapAtHeight.{u, v, w, max u v w z t} f ≫
        cyclicBicomplexMapAtHeight.{u, w, z, max u v w z t} g =
      cyclicBicomplexMapAtHeight.{u, v, z, max u v w z t} (g.comp f) := by
  apply HomologicalComplex.hom_ext
  intro p
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  change (((cyclicBicomplexMapAtHeight.{u, w, z, max u v w z t} g).f p).f q).hom
      ((((cyclicBicomplexMapAtHeight.{u, v, w, max u v w z t} f).f p).f q).hom
        (ULift.up x)) = _
  rw [cyclicBicomplexMapAtHeight_f_f_up, cyclicBicomplexMapAtHeight_f_f_up,
    cyclicBicomplexMapAtHeight_f_f_up]
  apply ULift.ext
  exact LinearMap.congr_fun
    (TensorPower.consLevelMap_comp (f : A →ₗ[k] B) (g : B →ₗ[k] D) q) x

end Composition

end Maps

section SameUniverse

variable {B : Type v} [NonUnitalRing B] [Module k B]
  [IsScalarTower k B B] [SMulCommClass k B B]

/-- In one algebra universe, the common-height map is the native lift of the ordinary cyclic map. -/
theorem cyclic_bicomplex_map_at_height_same_universe (f : A →ₙₐ[k] B) :
    cyclicBicomplexMapAtHeight.{u, v, v, t} f =
      (((ModuleCat.uliftFunctor.{max u v t, max u v} k).mapHomologicalComplex
        (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (cyclicBicomplexHom f) := by
  apply HomologicalComplex.hom_ext
  intro p
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  have hr :
      ((ModuleCat.uliftFunctor.{max u v t, max u v} k).map
        (((cyclicBicomplexHom f).f p).f q)).hom (ULift.up x) =
      ULift.up (TensorPower.consLevelMap (f : A →ₗ[k] B) q x) := by
    rw [cyclicBicomplexHom_f_f] <;> rfl
  exact (cyclicBicomplexMapAtHeight_f_f_up f p q x).trans hr.symm

/-- Identity algebra transport preserves the actual lifted cyclic SBI presentation. -/
theorem cyclic_sbi_presentation_map_at_height_id :
    cyclicSBIPresentationMapAtHeight.{u, v, t, v} k A (NonUnitalAlgHom.id k A) =
      𝟙 (cyclicConnesSBIPresentationAtHeight.{u, v, t} k A) := by
  let L := ((ModuleCat.uliftFunctor.{max u v t, max u v} k).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)
  let R := cyclicBicomplexAtHeight.{u, v, t} k A
  apply ConnesSBIPresentation.hom_ext
  · change R.partialTotalHom (cyclicBicomplexMapAtHeight.{u, v, v, t}
      (NonUnitalAlgHom.id k A)) 1 = 𝟙 _
    rw [cyclic_bicomplex_map_at_height_same_universe, cyclicBicomplexHom_id, L.map_id]
    exact R.partialTotalHom_id 1
  · change partialTotalCokernelShortComplexMap (cyclicBicomplexMapAtHeight.{u, v, v, t}
      (NonUnitalAlgHom.id k A)) 1 = 𝟙 _
    rw [cyclic_bicomplex_map_at_height_same_universe, cyclicBicomplexHom_id, L.map_id]
    exact partialTotalCokernelShortComplexMap_id R 1

variable {D : Type v} [NonUnitalRing D] [Module k D]
  [IsScalarTower k D D] [SMulCommClass k D D]

/-- Ordinary algebra-map composition preserves the actual lifted SBI presentation morphisms. -/
theorem cyclic_sbi_presentation_map_at_height_comp (f : A →ₙₐ[k] B) (g : B →ₙₐ[k] D) :
    cyclicSBIPresentationMapAtHeight.{u, v, t, v} k A (g.comp f) =
      cyclicSBIPresentationMapAtHeight.{u, v, t, v} k A f ≫
        cyclicSBIPresentationMapAtHeight.{u, v, t, v} k B g := by
  let L := ((ModuleCat.uliftFunctor.{max u v t, max u v} k).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)
  let R := cyclicBicomplexAtHeight.{u, v, t} k A
  apply ConnesSBIPresentation.hom_ext
  · change R.partialTotalHom (cyclicBicomplexMapAtHeight.{u, v, v, t} (g.comp f)) 1 =
      R.partialTotalHom (cyclicBicomplexMapAtHeight.{u, v, v, t} f) 1 ≫
        (cyclicBicomplexAtHeight.{u, v, t} k B).partialTotalHom
          (cyclicBicomplexMapAtHeight.{u, v, v, t} g) 1
    rw [cyclic_bicomplex_map_at_height_same_universe,
      cyclic_bicomplex_map_at_height_same_universe,
      cyclic_bicomplex_map_at_height_same_universe, cyclicBicomplexHom_comp, L.map_comp]
    exact R.partialTotalHom_comp _ _ 1
  · change partialTotalCokernelShortComplexMap
      (cyclicBicomplexMapAtHeight.{u, v, v, t} (g.comp f)) 1 =
      partialTotalCokernelShortComplexMap (cyclicBicomplexMapAtHeight.{u, v, v, t} f) 1 ≫
        partialTotalCokernelShortComplexMap (cyclicBicomplexMapAtHeight.{u, v, v, t} g) 1
    rw [cyclic_bicomplex_map_at_height_same_universe,
      cyclic_bicomplex_map_at_height_same_universe,
      cyclic_bicomplex_map_at_height_same_universe, cyclicBicomplexHom_comp, L.map_comp]
    exact partialTotalCokernelShortComplexMap_comp _ _ 1

end SameUniverse

end ModuleCat.Algebra.Hochschild.NonUnital
