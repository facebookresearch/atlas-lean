/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.Matrix.StableCyclicMorita
public import MathlibExt.Algebra.Homology.Hochschild.Matrix.CyclicMoritaSBI
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.CyclicSBIAtHeight
public import MathlibExt.Algebra.Homology.SBISequence.Colimits

/-!
# SBI compatibility of stable cyclic matrix trace

The positive matrix cyclic SBI presentations form a diagram under the actual
top-left zero-extension maps. Their I, S and native connecting B maps have
pointwise colimits. Exact colimits identify those ordinary and cyclic terms
with homology of the corresponding complex colimits.

Generalized trace is a morphism from this stable SBI diagram to the canonical
carrier-lifted cyclic SBI diagram of A. Every finite positive-size component
is a proved ordinary and cyclic Morita isomorphism, so the connected colimit
trace is an earned SBI-diagram isomorphism. Its I/S/B compatibility retains the
native period-two translation and connecting-map convention.

The ground ring is commutative, A is a possibly noncommutative unital algebra,
and the carrier and index universes are independent. No flatness or stable SBI
comparison is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂
open ModuleCat.Algebra.Hochschild.NonUnital

universe u v t j j'

namespace ModuleCat.Algebra.Hochschild.Matrix.StableCyclicSBI

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]

private def zeroExtension {r s : ℕ} (h : r ≤ s) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) A →ₙₐ[k]
      Matrix (Fin (s + 1)) (Fin (s + 1)) A :=
  Matrix.zeroExtendAlgHom (k := k) (A := A) (Nat.succ_le_succ h)

/-- The positive matrix stages carry their actual lifted two-column SBI presentations. -/
def finitePresentationDiagramAt : ℕ ⥤ ConnesSBIPresentation (A := ModuleCat.{max u v t} k) where
  obj r := cyclicConnesSBIPresentationAtHeight.{u, v, t} k
    (Matrix (Fin (r + 1)) (Fin (r + 1)) A)
  map {r s} h := cyclicSBIPresentationMapAtHeight.{u, v, t, v} k
    (Matrix (Fin (r + 1)) (Fin (r + 1)) A) (zeroExtension k A (leOfHom h))
  map_id r := by
    have hz : zeroExtension k A (le_rfl : r ≤ r) =
        NonUnitalAlgHom.id k (Matrix (Fin (r + 1)) (Fin (r + 1)) A) := by
      ext X : 1
      exact Matrix.zeroExtend_self X
    change cyclicSBIPresentationMapAtHeight.{u, v, t, v} k _
      (zeroExtension k A (le_rfl : r ≤ r)) = 𝟙 _
    rw [hz, cyclic_sbi_presentation_map_at_height_id]
  map_comp {r s q} f g := by
    have hz : (zeroExtension k A (leOfHom g)).comp (zeroExtension k A (leOfHom f)) =
        zeroExtension k A (leOfHom (f ≫ g)) := by
      ext X : 1
      exact Matrix.zeroExtend_comp (Nat.succ_le_succ (leOfHom f))
        (Nat.succ_le_succ (leOfHom g)) X
    change cyclicSBIPresentationMapAtHeight.{u, v, t, v} k _
        (zeroExtension k A (leOfHom (f ≫ g))) = _
    rw [← hz]
    exact cyclic_sbi_presentation_map_at_height_comp k _ _ _

/-- The finite SBI functor retains the actual I, S and B maps at every positive matrix size. -/
abbrev finiteSBIDiagramAt : ℕ ⥤ NatSBIDiagram (A := ModuleCat.{max u v t} k) :=
  finitePresentationDiagramAt.{u, v, t} k A ⋙ ConnesSBIPresentation.sbiDiagramFunctor

variable {J : Type j} [Category.{j'} J]

/-- The ordinary complex diagram is formed from the actual first two lifted cyclic columns. -/
abbrev ordinaryDiagramAt (G : J ⥤ ℕ) : J ⥤ ChainComplex (ModuleCat.{max u v t} k) ℕ :=
  G ⋙ finitePresentationDiagramAt.{u, v, t} k A ⋙ ConnesSBIPresentation.ordinaryFunctor

/-- The cyclic complex diagram is the existing positive matrix cyclic-total diagram. -/
abbrev cyclicDiagramAt (G : J ⥤ ℕ) : J ⥤ ChainComplex (ModuleCat.{max u v t} k) ℕ :=
  G ⋙ StableCyclicMorita.finiteDiagramAt.{u, v, max u v t} k A

private def ordinaryFamilyIsoAt (G : J ⥤ ℕ) (n : ℕ) :
    ordinaryDiagramAt.{u, v, t} k A G ⋙
        homologyFunctor (ModuleCat.{max u v t} k) (ComplexShape.down ℕ) n ≅
      (G ⋙ finiteSBIDiagramAt.{u, v, t} k A) ⋙ NatSBIDiagram.evalH n :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (by intro i j f; rw [Category.comp_id, Category.id_comp])

private def cyclicFamilyIsoAt (G : J ⥤ ℕ) (n : ℕ) :
    cyclicDiagramAt.{u, v, t} k A G ⋙
        homologyFunctor (ModuleCat.{max u v t} k) (ComplexShape.down ℕ) n ≅
      (G ⋙ finiteSBIDiagramAt.{u, v, t} k A) ⋙ NatSBIDiagram.evalHC n :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (by
      intro i j f
      rw [Category.comp_id, Category.id_comp]
      change homologyMap (HomologicalComplex₂.total.map
          ((((ModuleCat.uliftFunctor.{max u v t, max u v} k).mapHomologicalComplex
            (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).map
              (cyclicBicomplexHom (zeroExtension k A (leOfHom (G.map f)))))
          (ComplexShape.down ℕ)) n =
        homologyMap (HomologicalComplex₂.total.map
          (cyclicBicomplexMapAtHeight.{u, v, v, t}
            (zeroExtension k A (leOfHom (G.map f)))) (ComplexShape.down ℕ)) n
      rw [cyclic_bicomplex_map_at_height_same_universe])

variable [HasColimitsOfShape J (ModuleCat.{max u v t} k)]

/-- The stable ordinary term uses a native colimit of the actual first-two-column complexes. -/
abbrev stableOrdinaryComplexAt (G : J ⥤ ℕ) : ChainComplex (ModuleCat.{max u v t} k) ℕ :=
  colimit (ordinaryDiagramAt.{u, v, t} k A G)

variable [HasExactColimitsOfShape J (ModuleCat.{max u v t} k)]

private def ordinaryColimitIsoAt (G : J ⥤ ℕ) (n : ℕ) :
    (stableOrdinaryComplexAt.{u, v, t} k A G).homology n ≅
      (NatSBIDiagram.colimitDiagram (G ⋙ finiteSBIDiagramAt.{u, v, t} k A)).H n :=
  homologyColimitIso (ordinaryDiagramAt.{u, v, t} k A G) n ≪≫
    HasColimit.isoOfNatIso (ordinaryFamilyIsoAt.{u, v, t} k A G n)

private def cyclicColimitIsoAt (G : J ⥤ ℕ) (n : ℕ) :
    (StableCyclicMorita.stableComplexAt.{u, v, max u v t} k A G).homology n ≅
      (NatSBIDiagram.colimitDiagram (G ⋙ finiteSBIDiagramAt.{u, v, t} k A)).HC n :=
  homologyColimitIso (cyclicDiagramAt.{u, v, t} k A G) n ≪≫
    HasColimit.isoOfNatIso (cyclicFamilyIsoAt.{u, v, t} k A G n)

/-- The stable SBI maps are the actual colimits of finite I/S/B, in complex-homology coordinates. -/
def stableSBIDiagramAt (G : J ⥤ ℕ) : NatSBIDiagram (A := ModuleCat.{max u v t} k) where
  H n := (stableOrdinaryComplexAt.{u, v, t} k A G).homology n
  HC n := (StableCyclicMorita.stableComplexAt.{u, v, max u v t} k A G).homology n
  I n := (ordinaryColimitIsoAt.{u, v, t} k A G n).hom ≫
    (NatSBIDiagram.colimitDiagram (G ⋙ finiteSBIDiagramAt.{u, v, t} k A)).I n ≫
      (cyclicColimitIsoAt.{u, v, t} k A G n).inv
  S n := (cyclicColimitIsoAt.{u, v, t} k A G (n + 2)).hom ≫
    (NatSBIDiagram.colimitDiagram (G ⋙ finiteSBIDiagramAt.{u, v, t} k A)).S n ≫
      (cyclicColimitIsoAt.{u, v, t} k A G n).inv
  B n := (cyclicColimitIsoAt.{u, v, t} k A G n).hom ≫
    (NatSBIDiagram.colimitDiagram (G ⋙ finiteSBIDiagramAt.{u, v, t} k A)).B n ≫
      (ordinaryColimitIsoAt.{u, v, t} k A G (n + 1)).inv
  S_comp_B n := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, NatSBIDiagram.S_comp_B_assoc, comp_zero]
  B_comp_I n := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, NatSBIDiagram.B_comp_I_assoc, comp_zero]
  I_comp_S n := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, NatSBIDiagram.I_comp_S_assoc, comp_zero]

/-- The structural comparison is the native homology-of-exact-colimits comparison on both terms. -/
def stableToColimitIsoAt (G : J ⥤ ℕ) :
    stableSBIDiagramAt.{u, v, t} k A G ≅
      NatSBIDiagram.colimitDiagram (G ⋙ finiteSBIDiagramAt.{u, v, t} k A) :=
  NatSBIDiagram.Hom.isoOfComponents (ordinaryColimitIsoAt.{u, v, t} k A G)
    (cyclicColimitIsoAt.{u, v, t} k A G)
    (fun n => by simp only [stableSBIDiagramAt, Category.assoc, Iso.inv_hom_id, comp_id])
    (fun n => by simp only [stableSBIDiagramAt, Category.assoc, Iso.inv_hom_id, comp_id])
    (fun n => by simp only [stableSBIDiagramAt, Category.assoc, Iso.inv_hom_id, comp_id])

/-- A genuine finite matrix stage enters the stable I/S/B diagram through its native colimit leg. -/
def stageSBIDiagramMapAt (G : J ⥤ ℕ) (j : J) :
    (finiteSBIDiagramAt.{u, v, t} k A).obj (G.obj j) ⟶ stableSBIDiagramAt.{u, v, t} k A G :=
  NatSBIDiagram.ιColimit (G ⋙ finiteSBIDiagramAt.{u, v, t} k A) j ≫
    (stableToColimitIsoAt.{u, v, t} k A G).inv

/-- The ordinary stage map is homology of the actual first-two-column colimit injection. -/
@[simp]
theorem stage_sbi_hMap (G : J ⥤ ℕ) (j : J) (n : ℕ) :
    (stageSBIDiagramMapAt.{u, v, t} k A G j).hMap n =
      homologyMap (colimit.ι (ordinaryDiagramAt.{u, v, t} k A G) j) n := by
  change colimit.ι ((G ⋙ finiteSBIDiagramAt.{u, v, t} k A) ⋙ NatSBIDiagram.evalH n) j ≫
      ((HasColimit.isoOfNatIso (ordinaryFamilyIsoAt.{u, v, t} k A G n)).inv ≫
        (homologyColimitIso (ordinaryDiagramAt.{u, v, t} k A G) n).inv) = _
  have hi : (ordinaryFamilyIsoAt.{u, v, t} k A G n).inv.app j = 𝟙 _ := rfl
  rw [HasColimit.ι_isoOfNatIso_inv_assoc, hi, Category.id_comp,
    ι_comp_homologyColimitIso_inv]

/-- The cyclic stage map is homology of the existing positive cyclic-total colimit injection. -/
@[simp]
theorem stage_sbi_hcMap (G : J ⥤ ℕ) (j : J) (n : ℕ) :
    (stageSBIDiagramMapAt.{u, v, t} k A G j).hcMap n =
      homologyMap (colimit.ι (cyclicDiagramAt.{u, v, t} k A G) j) n := by
  change colimit.ι ((G ⋙ finiteSBIDiagramAt.{u, v, t} k A) ⋙ NatSBIDiagram.evalHC n) j ≫
      ((HasColimit.isoOfNatIso (cyclicFamilyIsoAt.{u, v, t} k A G n)).inv ≫
        (homologyColimitIso (cyclicDiagramAt.{u, v, t} k A G) n).inv) = _
  have hi : (cyclicFamilyIsoAt.{u, v, t} k A G n).inv.app j = 𝟙 _ := rfl
  rw [HasColimit.ι_isoOfNatIso_inv_assoc, hi, Category.id_comp,
    ι_comp_homologyColimitIso_inv]

private theorem trace_period_square (r : ℕ) :
    HomologicalComplex.restrictionMap (cyclicBicomplexTraceAtHeight.{u, v, max u v t} k A (r + 1))
        (_root_.partialTotalOuterEmbedding 2) ≫
        (cyclicOuterTailTwoIsoAtHeight.{u, v, t} k A).hom =
      (cyclicOuterTailTwoIsoAtHeight.{u, v, t} k
        (Matrix (Fin (r + 1)) (Fin (r + 1)) A)).hom ≫
        cyclicBicomplexTraceAtHeight.{u, v, max u v t} k A (r + 1) := by
  apply HomologicalComplex.hom_ext
  intro p
  apply HomologicalComplex.hom_ext
  intro q
  change ((cyclicBicomplexTraceAtHeight.{u, v, max u v t} k A (r + 1)).f (p + 2)).f q ≫ _ =
    _ ≫ ((cyclicBicomplexTraceAtHeight.{u, v, max u v t} k A (r + 1)).f p).f q
  rw [cyclic_outer_tail_iso_at_height_hom_f_f, cyclic_outer_tail_iso_at_height_hom_f_f,
    Category.comp_id, Category.id_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  exact (cyclicBicomplexTraceAtHeight_f_f_up (r + 1) (p + 2) q x).trans
    (cyclicBicomplexTraceAtHeight_f_f_up (r + 1) p q x).symm

private def finiteTracePresentationAt (r : ℕ) :
    (finitePresentationDiagramAt.{u, v, t} k A).obj r ⟶
      cyclicConnesSBIPresentationAtHeight.{u, v, t} k A :=
  cyclicSBIPresentationHomAtHeight.{u, v, t, v} k
    (Matrix (Fin (r + 1)) (Fin (r + 1)) A)
    (cyclicBicomplexTraceAtHeight.{u, v, max u v t} k A (r + 1))
    (trace_period_square.{u, v, t} k A r)

/-- The actual positive finite-stage generalized trace on the first two lifted cyclic columns. -/
def finiteOrdinaryTraceAt (r : ℕ) :
    ((finitePresentationDiagramAt.{u, v, t} k A).obj r).ordinary ⟶
      (cyclicConnesSBIPresentationAtHeight.{u, v, t} k A).ordinary :=
  (cyclicBicomplexAtHeight.{u, v, t} k
    (Matrix (Fin (r + 1)) (Fin (r + 1)) A)).partialTotalHom
      (cyclicBicomplexTraceAtHeight.{u, v, max u v t} k A (r + 1)) 1

/-- The finite trace preserves the actual lifted cyclic inclusion, periodicity
 and connecting maps. -/
def finiteTraceSBIDiagramMapAt (r : ℕ) :
    (finiteSBIDiagramAt.{u, v, t} k A).obj r ⟶ cyclicSBIDiagramAtHeight.{u, v, t} k A :=
  (finiteTracePresentationAt.{u, v, t} k A r).toSBIHom

private theorem zero_extension_trace_square {r s : ℕ} (h : r ≤ s) :
    cyclicBicomplexMapAtHeight.{u, v, v, t} (zeroExtension k A h) ≫
        cyclicBicomplexTraceAtHeight.{u, v, max u v t} k A (s + 1) =
      cyclicBicomplexTraceAtHeight.{u, v, max u v t} k A (r + 1) := by
  let L := ((ModuleCat.uliftFunctor.{max u v t, max u v} k).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)
  rw [cyclic_bicomplex_map_at_height_same_universe]
  change L.map (cyclicBicomplexHom (zeroExtension k A h)) ≫
      L.map (cyclicBicomplexTrace k A (s + 1)) = L.map (cyclicBicomplexTrace k A (r + 1))
  rw [← L.map_comp, cyclicBicomplex_zeroExtend_trace]

private def tracePresentationNatAt : finitePresentationDiagramAt.{u, v, t} k A ⟶
    (Functor.const ℕ).obj (cyclicConnesSBIPresentationAtHeight.{u, v, t} k A) where
  app r := finiteTracePresentationAt.{u, v, t} k A r
  naturality := by
    intro r s h
    rw [Category.comp_id]
    let R := cyclicBicomplexAtHeight.{u, v, t} k (Matrix (Fin (r + 1)) (Fin (r + 1)) A)
    let ψ := cyclicBicomplexMapAtHeight.{u, v, v, t} (zeroExtension k A (leOfHom h))
    let τ := cyclicBicomplexTraceAtHeight.{u, v, max u v t} k A (s + 1)
    let σ := cyclicBicomplexTraceAtHeight.{u, v, max u v t} k A (r + 1)
    have he : ψ ≫ τ = σ := zero_extension_trace_square.{u, v, t} k A (leOfHom h)
    apply ConnesSBIPresentation.hom_ext
    · change R.partialTotalHom ψ 1 ≫ _ = R.partialTotalHom σ 1
      rw [← R.partialTotalHom_comp ψ τ 1, he]
    · change partialTotalCokernelShortComplexMap ψ 1 ≫
        partialTotalCokernelShortComplexMap τ 1 = partialTotalCokernelShortComplexMap σ 1
      rw [← partialTotalCokernelShortComplexMap_comp ψ τ 1, he]

private def traceDiagramNatAt : finiteSBIDiagramAt.{u, v, t} k A ⟶
    (Functor.const ℕ).obj (cyclicSBIDiagramAtHeight.{u, v, t} k A) :=
  Functor.whiskerRight (tracePresentationNatAt.{u, v, t} k A)
      ConnesSBIPresentation.sbiDiagramFunctor ≫
    (Functor.constComp ℕ (cyclicConnesSBIPresentationAtHeight.{u, v, t} k A)
      ConnesSBIPresentation.sbiDiagramFunctor).hom

private theorem trace_diagram_nat_app (r : ℕ) :
    (traceDiagramNatAt.{u, v, t} k A).app r = finiteTraceSBIDiagramMapAt.{u, v, t} k A r := by
  change finiteTraceSBIDiagramMapAt.{u, v, t} k A r ≫ 𝟙 _ = _
  exact Category.comp_id _

private theorem finite_trace_hMap (r n : ℕ) :
    ((traceDiagramNatAt.{u, v, t} k A).app r).hMap n =
      homologyMap (finiteTracePresentationAt.{u, v, t} k A r).ordinaryMap n := by
  change homologyMap (finiteTracePresentationAt.{u, v, t} k A r).ordinaryMap n ≫ 𝟙 _ = _
  exact Category.comp_id _

@[simp]
theorem finite_trace_sbi_hMap (r n : ℕ) :
    (finiteTraceSBIDiagramMapAt.{u, v, t} k A r).hMap n =
      homologyMap (finiteOrdinaryTraceAt.{u, v, t} k A r) n := rfl

@[simp]
theorem finite_trace_sbi_hcMap (r n : ℕ) :
    (finiteTraceSBIDiagramMapAt.{u, v, t} k A r).hcMap n =
      homologyMap (cyclicTotalTraceAtHeight.{u, v, max u v t} k A (r + 1)) n := rfl

private theorem finite_trace_hcMap (r n : ℕ) :
    ((traceDiagramNatAt.{u, v, t} k A).app r).hcMap n =
      homologyMap (cyclicTotalTraceAtHeight.{u, v, max u v t} k A (r + 1)) n := by
  change homologyMap (cyclicTotalTraceAtHeight.{u, v, max u v t} k A (r + 1)) n ≫ 𝟙 _ = _
  exact Category.comp_id _

private theorem finite_ordinary_trace_quasiIso (r : ℕ) :
    QuasiIso (finiteTracePresentationAt.{u, v, t} k A r).ordinaryMap := by
  let ψ := cyclicBicomplexTraceAtHeight.{u, v, max u v t} k A (r + 1)
  have hp (p : ℕ) : QuasiIso (ψ.f p) := by
    let U := ModuleCat.uliftFunctor.{max u v t, max u v} k
    letI : QuasiIso ((cyclicBicomplexTrace k A (r + 1)).f p) :=
      cyclicBicomplexTrace_objwise_quasiIso k A (r + 1) 0 p
    change QuasiIso ((U.mapHomologicalComplex (ComplexShape.down ℕ)).map
      ((cyclicBicomplexTrace k A (r + 1)).f p))
    infer_instance
  exact HomologicalComplex₂.quasiIso_partialTotalHom_of_objwise ψ hp 1

private theorem finite_trace_sbi_isIso (r : ℕ) :
    IsIso ((traceDiagramNatAt.{u, v, t} k A).app r) := by
  letI : ∀ n : ℕ, IsIso (((traceDiagramNatAt.{u, v, t} k A).app r).hMap n) := fun n => by
    rw [finite_trace_hMap]
    letI : QuasiIso (finiteTracePresentationAt.{u, v, t} k A r).ordinaryMap :=
      finite_ordinary_trace_quasiIso.{u, v, t} k A r
    infer_instance
  letI : ∀ n : ℕ, IsIso (((traceDiagramNatAt.{u, v, t} k A).app r).hcMap n) := fun n => by
    rw [finite_trace_hcMap]
    letI : QuasiIso (cyclicTotalTraceAtHeight.{u, v, max u v t} k A (r + 1)) :=
      cyclicTotalTraceAtHeight_quasiIso k A (r + 1) 0
    infer_instance
  exact NatSBIDiagram.Hom.isIso_of_components _

variable [IsConnected J]

/-- The stable generalized trace is the colimit of the actual finite SBI presentation maps. -/
def traceSBIDiagramMapAt (G : J ⥤ ℕ) :
    stableSBIDiagramAt.{u, v, t} k A G ⟶ cyclicSBIDiagramAtHeight.{u, v, t} k A :=
  (stableToColimitIsoAt.{u, v, t} k A G).hom ≫
    NatSBIDiagram.colimitFunctor.map
      (Functor.whiskerLeft G (traceDiagramNatAt.{u, v, t} k A)) ≫
        (NatSBIDiagram.constantColimitIso (J := J)
          (cyclicSBIDiagramAtHeight.{u, v, t} k A)).hom

/-- A stage injection followed by stable trace is the original finite native SBI trace. -/
@[reassoc]
theorem stage_sbi_comp_trace (G : J ⥤ ℕ) (j : J) :
    stageSBIDiagramMapAt.{u, v, t} k A G j ≫ traceSBIDiagramMapAt.{u, v, t} k A G =
      finiteTraceSBIDiagramMapAt.{u, v, t} k A (G.obj j) := by
  change (NatSBIDiagram.ιColimit _ j ≫ (stableToColimitIsoAt.{u, v, t} k A G).inv) ≫
    ((stableToColimitIsoAt.{u, v, t} k A G).hom ≫ _ ≫ _) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [NatSBIDiagram.ι_colimit_map_assoc, NatSBIDiagram.ι_constant_colimit_iso,
    Category.comp_id, trace_diagram_nat_app]

/-- The stable cyclic trace component is homology of the actual cyclic-total colimit trace. -/
@[simp]
theorem stable_trace_hcMap (G : J ⥤ ℕ) (n : ℕ) :
    (traceSBIDiagramMapAt.{u, v, t} k A G).hcMap n =
      homologyMap (StableCyclicMorita.stableTraceAt.{u, v, max u v t} k A G) n := by
  let K := cyclicDiagramAt.{u, v, t} k A G
  apply (cancel_epi (homologyColimitIso K n).inv).1
  apply colimit.hom_ext
  intro j
  simp only [ι_comp_homologyColimitIso_inv_assoc]
  have h := congrArg (fun f => f.hcMap n) (stage_sbi_comp_trace.{u, v, t} k A G j)
  rw [NatSBIDiagram.comp_hcMap, stage_sbi_hcMap, finite_trace_sbi_hcMap] at h
  rw [h, ← homologyMap_comp, StableCyclicMorita.ι_stable_trace] <;> rfl

/-- Stable cyclic Morita trace is an earned isomorphism of complete I/S/B diagrams. -/
def traceSBIDiagramIsoAt (G : J ⥤ ℕ) :
    stableSBIDiagramAt.{u, v, t} k A G ≅ cyclicSBIDiagramAtHeight.{u, v, t} k A := by
  let τ := Functor.whiskerLeft G (traceDiagramNatAt.{u, v, t} k A)
  letI : ∀ j : J, IsIso (τ.app j) := fun j => finite_trace_sbi_isIso.{u, v, t} k A (G.obj j)
  letI : IsIso τ := NatIso.isIso_of_isIso_app τ
  letI : IsIso (traceSBIDiagramMapAt.{u, v, t} k A G) := by
    change IsIso ((stableToColimitIsoAt.{u, v, t} k A G).hom ≫
      NatSBIDiagram.colimitFunctor.map τ ≫
        (NatSBIDiagram.constantColimitIso (J := J)
          (cyclicSBIDiagramAtHeight.{u, v, t} k A)).hom)
    infer_instance
  exact asIso (traceSBIDiagramMapAt.{u, v, t} k A G)

@[simp]
theorem trace_sbi_iso_hom (G : J ⥤ ℕ) :
    (traceSBIDiagramIsoAt.{u, v, t} k A G).hom = traceSBIDiagramMapAt.{u, v, t} k A G := rfl

/-- Exactness of stable I/S/B is transported from the actual scalar cyclic SBI presentation. -/
theorem stable_sbi_exact (G : J ⥤ ℕ) : (stableSBIDiagramAt.{u, v, t} k A G).Exact :=
  NatSBIDiagram.exact_of_iso (traceSBIDiagramIsoAt.{u, v, t} k A G).symm
    (cyclic_sbi_at_height_exact.{u, v, t} k A)

/-- The actual stable sequence retains the connective I0 isomorphism and I1 epimorphism. -/
theorem stable_sbi_connective (G : J ⥤ ℕ) :
    (stableSBIDiagramAt.{u, v, t} k A G).ConnectiveBoundary := by
  let e := traceSBIDiagramIsoAt.{u, v, t} k A G
  let c := (cyclicConnesSBIPresentationAtHeight.{u, v, t} k A).sbiDiagram_connectiveBoundary
  letI : IsIso ((cyclicSBIDiagramAtHeight.{u, v, t} k A).I 0) := c.isIso_I_zero
  letI : Epi ((cyclicSBIDiagramAtHeight.{u, v, t} k A).I 1) := c.epi_I_one
  have hi (n : ℕ) : (stableSBIDiagramAt.{u, v, t} k A G).I n =
      ((NatSBIDiagram.evalH n).mapIso e).hom ≫
        (cyclicSBIDiagramAtHeight.{u, v, t} k A).I n ≫
          ((NatSBIDiagram.evalHC n).mapIso e).inv := by
    apply (cancel_mono ((NatSBIDiagram.evalHC n).mapIso e).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (traceSBIDiagramMapAt.{u, v, t} k A G).I_naturality n
  refine ⟨?_, ?_⟩
  · rw [hi]
    infer_instance
  · rw [hi]
    infer_instance

/-- Stable trace preserves the actual SBI inclusion. -/
@[reassoc]
theorem stable_trace_I (G : J ⥤ ℕ) (n : ℕ) :
    (stableSBIDiagramAt.{u, v, t} k A G).I n ≫
        (traceSBIDiagramMapAt.{u, v, t} k A G).hcMap n =
      (traceSBIDiagramMapAt.{u, v, t} k A G).hMap n ≫
        (cyclicSBIDiagramAtHeight.{u, v, t} k A).I n :=
  (traceSBIDiagramMapAt.{u, v, t} k A G).I_naturality n

/-- Stable trace preserves the native period-two SBI map. -/
@[reassoc]
theorem stable_trace_S (G : J ⥤ ℕ) (n : ℕ) :
    (stableSBIDiagramAt.{u, v, t} k A G).S n ≫
        (traceSBIDiagramMapAt.{u, v, t} k A G).hcMap n =
      (traceSBIDiagramMapAt.{u, v, t} k A G).hcMap (n + 2) ≫
        (cyclicSBIDiagramAtHeight.{u, v, t} k A).S n :=
  (traceSBIDiagramMapAt.{u, v, t} k A G).S_naturality n

/-- Stable trace preserves the native short-exact-sequence connecting map B. -/
@[reassoc]
theorem stable_trace_B (G : J ⥤ ℕ) (n : ℕ) :
    (stableSBIDiagramAt.{u, v, t} k A G).B n ≫
        (traceSBIDiagramMapAt.{u, v, t} k A G).hMap (n + 1) =
      (traceSBIDiagramMapAt.{u, v, t} k A G).hcMap n ≫
        (cyclicSBIDiagramAtHeight.{u, v, t} k A).B n :=
  (traceSBIDiagramMapAt.{u, v, t} k A G).B_naturality n

private def ordinaryTraceCoconeAt (G : J ⥤ ℕ) : Cocone (ordinaryDiagramAt.{u, v, t} k A G) where
  pt := (cyclicConnesSBIPresentationAtHeight.{u, v, t} k A).ordinary
  ι :=
    { app j := finiteOrdinaryTraceAt.{u, v, t} k A (G.obj j)
      naturality := by
        intro i j f
        have h := (Functor.whiskerRight (tracePresentationNatAt.{u, v, t} k A)
          ConnesSBIPresentation.ordinaryFunctor).naturality (G.map f)
        change (ordinaryDiagramAt.{u, v, t} k A G).map f ≫
            finiteOrdinaryTraceAt.{u, v, t} k A (G.obj j) =
          finiteOrdinaryTraceAt.{u, v, t} k A (G.obj i) ≫ 𝟙 _ at h
        exact h }

/-- The ordinary stable trace is the native colimit of first-two-column generalized traces. -/
def ordinaryTraceAt (G : J ⥤ ℕ) :
    stableOrdinaryComplexAt.{u, v, t} k A G ⟶
      (cyclicConnesSBIPresentationAtHeight.{u, v, t} k A).ordinary :=
  colimit.desc _ (ordinaryTraceCoconeAt.{u, v, t} k A G)

/-- Each ordinary colimit injection followed by stable trace is its actual finite trace. -/
@[reassoc]
theorem ι_ordinary_trace (G : J ⥤ ℕ) (j : J) :
    colimit.ι (ordinaryDiagramAt.{u, v, t} k A G) j ≫ ordinaryTraceAt.{u, v, t} k A G =
      finiteOrdinaryTraceAt.{u, v, t} k A (G.obj j) :=
  colimit.ι_desc (ordinaryTraceCoconeAt.{u, v, t} k A G) j

/-- The ordinary stable SBI trace component is homology of the actual complex-colimit trace. -/
@[simp]
theorem stable_trace_hMap (G : J ⥤ ℕ) (n : ℕ) :
    (traceSBIDiagramMapAt.{u, v, t} k A G).hMap n =
      homologyMap (ordinaryTraceAt.{u, v, t} k A G) n := by
  let K := ordinaryDiagramAt.{u, v, t} k A G
  apply (cancel_epi (homologyColimitIso K n).inv).1
  apply colimit.hom_ext
  intro j
  simp only [ι_comp_homologyColimitIso_inv_assoc]
  have h := congrArg (fun f => f.hMap n) (stage_sbi_comp_trace.{u, v, t} k A G j)
  rw [NatSBIDiagram.comp_hMap, stage_sbi_hMap, finite_trace_sbi_hMap] at h
  rw [h, ← homologyMap_comp, ι_ordinary_trace]

/-- A change of positive matrix-size diagram induces the colimit of the actual finite SBI maps. -/
def sizeSBIDiagramMapAt {G G' : J ⥤ ℕ} (τ : G ⟶ G') :
    stableSBIDiagramAt.{u, v, t} k A G ⟶ stableSBIDiagramAt.{u, v, t} k A G' :=
  (stableToColimitIsoAt.{u, v, t} k A G).hom ≫
    NatSBIDiagram.colimitFunctor.map
      (Functor.whiskerRight τ (finiteSBIDiagramAt.{u, v, t} k A)) ≫
        (stableToColimitIsoAt.{u, v, t} k A G').inv

/-- Size transport follows the finite component of each actual matrix-stage injection. -/
@[reassoc]
theorem stage_sbi_size_map {G G' : J ⥤ ℕ} (τ : G ⟶ G') (j : J) :
    stageSBIDiagramMapAt.{u, v, t} k A G j ≫ sizeSBIDiagramMapAt.{u, v, t} k A τ =
      (finiteSBIDiagramAt.{u, v, t} k A).map (τ.app j) ≫
        stageSBIDiagramMapAt.{u, v, t} k A G' j := by
  change (NatSBIDiagram.ιColimit _ j ≫ (stableToColimitIsoAt.{u, v, t} k A G).inv) ≫
    ((stableToColimitIsoAt.{u, v, t} k A G).hom ≫ _ ≫ _) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [NatSBIDiagram.ι_colimit_map_assoc] <;> rfl

section Coefficients

universe w

variable {B : Type w} [Ring B] [Algebra k B]

private theorem coefficient_zero_square (f : A →ₐ[k] B) {r s : ℕ} (h : r ≤ s) :
    cyclicBicomplexMapAtHeight.{u, v, v, max u v w t} (zeroExtension k A h) ≫
        cyclicBicomplexMapAtHeight.{u, v, w, max u v w t}
          (f.mapMatrix (m := Fin (s + 1))).toNonUnitalAlgHom =
      cyclicBicomplexMapAtHeight.{u, v, w, max u v w t}
          (f.mapMatrix (m := Fin (r + 1))).toNonUnitalAlgHom ≫
        cyclicBicomplexMapAtHeight.{u, w, w, max u v w t} (zeroExtension k B h) := by
  have hz : (f.mapMatrix (m := Fin (s + 1))).toNonUnitalAlgHom.comp (zeroExtension k A h) =
      (zeroExtension k B h).comp (f.mapMatrix (m := Fin (r + 1))).toNonUnitalAlgHom := by
    ext X i l
    change f (Matrix.zeroExtend (Nat.succ_le_succ h) X i l) =
      Matrix.zeroExtend (Nat.succ_le_succ h) (X.map f) i l
    by_cases hi : i.val < r + 1 <;> by_cases hl : l.val < r + 1 <;>
      simp only [Matrix.zeroExtend_apply, hi, hl, ↓reduceDIte, Matrix.map_apply, map_zero]
  rw [cyclic_bicomplex_map_at_height_comp, cyclic_bicomplex_map_at_height_comp, hz]

private def coefficientPresentationNatAt (f : A →ₐ[k] B) :
    finitePresentationDiagramAt.{u, v, max u v w t} k A ⟶
      finitePresentationDiagramAt.{u, w, max u v w t} k B where
  app r := cyclicSBIPresentationMapAtHeight.{u, v, max u v w t, w} k
    (Matrix (Fin (r + 1)) (Fin (r + 1)) A)
      (f.mapMatrix (m := Fin (r + 1))).toNonUnitalAlgHom
  naturality := by
    intro r s h
    let R := cyclicBicomplexAtHeight.{u, v, max u v w t} k
      (Matrix (Fin (r + 1)) (Fin (r + 1)) A)
    let Z := cyclicBicomplexMapAtHeight.{u, v, v, max u v w t}
      (zeroExtension k A (leOfHom h))
    let Z' := cyclicBicomplexMapAtHeight.{u, w, w, max u v w t}
      (zeroExtension k B (leOfHom h))
    let F := cyclicBicomplexMapAtHeight.{u, v, w, max u v w t}
      (f.mapMatrix (m := Fin (r + 1))).toNonUnitalAlgHom
    let F' := cyclicBicomplexMapAtHeight.{u, v, w, max u v w t}
      (f.mapMatrix (m := Fin (s + 1))).toNonUnitalAlgHom
    have he : Z ≫ F' = F ≫ Z' := coefficient_zero_square.{u, v, t, w} k A f (leOfHom h)
    apply ConnesSBIPresentation.hom_ext
    · change R.partialTotalHom Z 1 ≫ _ = R.partialTotalHom F 1 ≫ _
      rw [← R.partialTotalHom_comp Z F' 1, ← R.partialTotalHom_comp F Z' 1, he]
    · change partialTotalCokernelShortComplexMap Z 1 ≫ partialTotalCokernelShortComplexMap F' 1 =
        partialTotalCokernelShortComplexMap F 1 ≫ partialTotalCokernelShortComplexMap Z' 1
      rw [← partialTotalCokernelShortComplexMap_comp Z F' 1,
        ← partialTotalCokernelShortComplexMap_comp F Z' 1, he]

private def coefficientDiagramNatAt (f : A →ₐ[k] B) :
    finiteSBIDiagramAt.{u, v, max u v w t} k A ⟶
      finiteSBIDiagramAt.{u, w, max u v w t} k B :=
  Functor.whiskerRight (coefficientPresentationNatAt.{u, v, t, w} k A f)
    ConnesSBIPresentation.sbiDiagramFunctor

variable [HasColimitsOfShape J (ModuleCat.{max u v w t} k)]
  [HasExactColimitsOfShape J (ModuleCat.{max u v w t} k)]

/-- Entrywise algebra transport gives the actual stable I/S/B morphism
 at a common carrier height. -/
def coefficientSBIDiagramMapAt (f : A →ₐ[k] B) (G : J ⥤ ℕ) :
    stableSBIDiagramAt.{u, v, max u v w t} k A G ⟶
      stableSBIDiagramAt.{u, w, max u v w t} k B G :=
  (stableToColimitIsoAt.{u, v, max u v w t} k A G).hom ≫
    NatSBIDiagram.colimitFunctor.map
      (Functor.whiskerLeft G (coefficientDiagramNatAt.{u, v, t, w} k A f)) ≫
        (stableToColimitIsoAt.{u, w, max u v w t} k B G).inv

/-- Coefficient transport carries each actual matrix-stage injection through its native SBI map. -/
@[reassoc]
theorem stage_sbi_coefficient_map (f : A →ₐ[k] B) (G : J ⥤ ℕ) (j : J) :
    stageSBIDiagramMapAt.{u, v, max u v w t} k A G j ≫
        coefficientSBIDiagramMapAt.{u, v, t, w} k A f G =
      cyclicSBIDiagramMapAtHeight.{u, v, max u v w t, w} k
          (Matrix (Fin (G.obj j + 1)) (Fin (G.obj j + 1)) A)
          (f.mapMatrix (m := Fin (G.obj j + 1))).toNonUnitalAlgHom ≫
        stageSBIDiagramMapAt.{u, w, max u v w t} k B G j := by
  change (NatSBIDiagram.ιColimit _ j ≫ (stableToColimitIsoAt.{u, v, max u v w t} k A G).inv) ≫
    ((stableToColimitIsoAt.{u, v, max u v w t} k A G).hom ≫ _ ≫ _) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [NatSBIDiagram.ι_colimit_map_assoc] <;> rfl

/-- The cyclic component is the existing stable coefficient map on the actual complex colimit. -/
@[simp]
theorem coefficient_sbi_hcMap (f : A →ₐ[k] B) (G : J ⥤ ℕ) (n : ℕ) :
    (coefficientSBIDiagramMapAt.{u, v, t, w} k A f G).hcMap n =
      homologyMap (StableCyclicMorita.stableCoefficientMapAt.{u, v, t, w} k A f G) n := by
  let K := cyclicDiagramAt.{u, v, max u v w t} k A G
  apply (cancel_epi (homologyColimitIso K n).inv).1
  apply colimit.hom_ext
  intro j
  simp only [ι_comp_homologyColimitIso_inv_assoc]
  have h := congrArg (fun m => m.hcMap n)
    (stage_sbi_coefficient_map.{u, v, t, w} k A f G j)
  rw [NatSBIDiagram.comp_hcMap, stage_sbi_hcMap, stage_sbi_hcMap] at h
  rw [h, ← homologyMap_comp, StableCyclicMorita.ι_stable_coefficient_map,
    homologyMap_comp] <;> rfl

/-- The cyclic trace component is natural for actual independent-world coefficient transport. -/
@[reassoc]
theorem coefficient_trace_hc_naturality (f : A →ₐ[k] B) (G : J ⥤ ℕ) (n : ℕ) :
    (coefficientSBIDiagramMapAt.{u, v, t, w} k A f G).hcMap n ≫
        (traceSBIDiagramMapAt.{u, w, max u v w t} k B G).hcMap n =
      (traceSBIDiagramMapAt.{u, v, max u v w t} k A G).hcMap n ≫
        (cyclicSBIDiagramMapAtHeight.{u, v, t, w} k A f.toNonUnitalAlgHom).hcMap n := by
  rw [coefficient_sbi_hcMap, stable_trace_hcMap, stable_trace_hcMap,
    ← homologyMap_comp, StableCyclicMorita.stable_coefficient_map_comp_trace,
    homologyMap_comp] <;> rfl

end Coefficients

end ModuleCat.Algebra.Hochschild.Matrix.StableCyclicSBI
