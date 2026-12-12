/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.CappedTelescope.Residues
public import MathlibExt.AlgebraicTopology.SimplicialSet.ChainComplexColimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Attaching the cone to the first sphere

Use actual singular simplices of the finite topological telescope, its first space, and
its cone. The square glued from those three simplicial sets comes with a canonical map to
the singular set of the topological mapping cone. The homology below is simplicial.
-/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicTopology HomologicalComplex
namespace CappedTelescope

variable {S : TopCat.{0}} (f : S ⟶ S)

abbrev sc (i : ℕ) := pushout (pair f i).hom (TopCat.toSSet.map (TopCat.coneBase S))
abbrev inner (i : ℕ) : TopCat.toSSet.obj (finite f i).right ⟶ sc f i := pushout.inl _ _
abbrev disk (i : ℕ) : TopCat.toSSet.obj (TopCat.cone S) ⟶ sc f i := pushout.inr _ _

instance mono_disk (i : ℕ) : Mono (disk f i) := by
  apply (NatTrans.mono_iff_mono_app _).mpr; intro j
  let E := SSet.evaluation.obj j
  let h := E.map_isPushout (IsPushout.of_hasPushout (pair f i).hom (TopCat.toSSet.map S.coneBase))
  exact Types.pushoutCocone_inr_mono_of_isColimit h.isColimit

abbrev cappedPair (i : ℕ) : SSetPair := .of (disk f i)

abbrev glue (i : ℕ) : pair f i ⟶ cappedPair f i :=
  SSetPair.homMk (TopCat.toSSet.map (TopCat.coneBase S)) (inner f i) (pushout.condition ..).symm

def toCap (i : ℕ) : sc f i ⟶ TopCat.toSSet.obj (cap f i) :=
  pushoutComparison TopCat.toSSet (finite f i).hom S.coneBase

def next (i : ℕ) : sc f i ⟶ sc f (i + 1) :=
  pushout.desc (TopCat.toSSet.map (extend f i).right ≫ inner f (i + 1)) (disk f (i + 1)) (by
    change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ ≫ _ = _
    rw [← Category.assoc, ← Functor.map_comp, Under.w]; exact pushout.condition ..)

lemma disk_next (i : ℕ) : disk f i ≫ next f i = disk f (i + 1) := pushout.inr_desc ..

abbrev nextPair (i : ℕ) : cappedPair f i ⟶ cappedPair f (i + 1) :=
  SSetPair.homMk (𝟙 (TopCat.toSSet.obj S.cone)) (next f i)
    ((Category.id_comp _).trans (disk_next f i).symm)

lemma glue_next (i : ℕ) : glue f i ≫ nextPair f i = pairStep f i ≫ glue f (i + 1) := by
  apply MorphismProperty.Arrow.Hom.ext
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact pushout.inl_desc ..

-- Only the square attaching this disk is used. Take its pushout on chains, then kill the disk.
private lemma glue_chain (i : ℕ) : IsIso (SSetPair.chainComplexMap (glue f i) Z) := by
  let P := pair f i; let Q := cappedPair f i; let u := glue f i
  let F := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj Z
  let sq := F.map_isPushout (IsPushout.of_hasPushout P.hom (TopCat.toSSet.map (TopCat.coneBase S)))
  let a := P.isColimitCokernelCoforkChainComplex Z
  let b := Q.isColimitCokernelCoforkChainComplex Z
  let e := a.coconePointUniqueUpToIso (cokernelIsCokernel (F.map P.hom))
  let t := b.coconePointUniqueUpToIso (cokernelIsCokernel (F.map Q.hom))
  let v := cokernel.map (F.map P.hom) (F.map Q.hom) (F.map u.hom.left) (F.map u.hom.right) sq.w
  have hv : IsIso v := isIso_cokernel_map_of_isPushout sq
  have ha : P.chainComplexπ Z ≫ e.hom = cokernel.π (F.map P.hom) :=
    a.comp_coconePointUniqueUpToIso_hom _ WalkingParallelPair.one
  have hb : Q.chainComplexπ Z ≫ t.hom = cokernel.π (F.map Q.hom) :=
    b.comp_coconePointUniqueUpToIso_hom _ WalkingParallelPair.one
  have : IsIso (e.hom ≫ v) := @IsIso.comp_isIso _ _ _ _ _ e.hom v (Iso.isIso_hom _) hv
  apply IsIso.of_isIso_fac_right (f := t.hom) (h := e.hom ≫ v)
  apply (cancel_epi (P.chainComplexπ Z)).mp
  have nat : P.chainComplexπ Z ≫ SSetPair.chainComplexMap u Z =
      F.map u.hom.right ≫ Q.chainComplexπ Z :=
    (((SSetPair.chainComplexFunctorπ _).app Z).naturality u).symm
  erw [← Category.assoc, nat, Category.assoc, hb, ← Category.assoc, ha]
  exact (cokernel.π_desc ..).symm

private def glued (i k : ℕ) : (pair f i).homology Z k ≅ (cappedPair f i).homology Z k := by
  have := glue_chain f i
  exact (homologyFunctor _ _ k).mapIso (asIso (SSetPair.chainComplexMap (glue f i) Z))

variable [Nonempty S]

private def diskPointIso (k : ℕ) : (H k).obj (TopCat.cone S) ≅ (H k).obj (TopCat.of PUnit) :=
  singularHomologyℤMapIso k _ (TopCat.conePoint S) (TopCat.coneContractingHomotopy S).symm
    (ContinuousMap.Homotopy.refl _)

private lemma disk_mono (i k : ℕ) : Mono (SSet.homologyMap (disk f i) Z k) := by
  let F := SSet.homologyFunctor (C := AddCommGrpCat.{0}) Z k
  let t := (TopCat.isTerminalPUnit.isTerminalObj TopCat.toSSet _).from (sc f i)
  have ht : disk f i ≫ t = TopCat.toSSet.map (TopCat.isTerminalPUnit.from S.cone) :=
    (TopCat.isTerminalPUnit.isTerminalObj TopCat.toSSet _).hom_ext _ _
  let e : F.obj (TopCat.toSSet.obj S.cone) ≅ F.obj (TopCat.toSSet.obj (TopCat.of PUnit)) :=
    diskPointIso (S := S) k
  have he : F.map (disk f i) ≫ F.map t = e.hom :=
    (F.map_comp ..).symm.trans (congrArg F.map ht)
  change Mono (F.map (disk f i)); exact mono_of_mono_fac he

private lemma disk_epi (i k : ℕ) : Epi ((cappedPair f i).homologyπ Z k) := by
  cases k with
  | zero => infer_instance
  | succ k =>
    let P := cappedPair f i; have : Mono (SSet.homologyMap P.hom Z k) := disk_mono f i k
    exact (P.homology_exact₃ Z (k + 1) k).epi_f (by
      change P.homologyδ Z (k + 1) k = 0
      rw [← cancel_mono (SSet.homologyMap P.hom Z k), P.homologyδ_comp Z (k + 1) k, zero_comp])

private lemma diskπ_iso (i k : ℕ) (hk : k ≠ 0) : IsIso ((cappedPair f i).homologyπ Z k) := by
  have z := (isZero_singularHomologyℤ_punit k hk).of_iso (diskPointIso (S := S) k)
  have := (cappedPair f i).homology_exact₂ Z k |>.mono_g (z.eq_zero_of_src _)
  have := disk_epi f i k
  exact isIso_of_mono_of_epi _

/-- **Capping the initial sphere converts relative classes to absolute classes.** Attach
the singular set of the topological cone on the first space to the singular set of a finite
telescope along the singular set of that first space. In each positive degree its integral
simplicial homology is canonically the relative homology of the telescope modulo the first space.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.4, printed p. 312, for the finite capped stages.
The comparison for the simplicial attachment on an arbitrary nonempty space is derived here. -/
@[no_expose] def capIso (i k : ℕ) (hk : k ≠ 0) :
    (pair f i).homology Z k ≅ (sc f i).homology Z k := by
  have := diskπ_iso f i k hk; exact glued f i k ≪≫ (asIso ((cappedPair f i).homologyπ Z k)).symm

lemma capIso_spec (i k : ℕ) (hk : k ≠ 0) : (capIso f i k hk).hom ≫ (cappedPair f i).homologyπ Z k =
    SSetPair.homologyMap (glue f i) Z k := by
  have := diskπ_iso f i k hk
  change (glued f i k).hom ≫ inv ((cappedPair f i).homologyπ Z k) ≫ _ = _
  rw [IsIso.inv_hom_id, Category.comp_id]; rfl

lemma capIso_next (i k : ℕ) (hk : k ≠ 0) :
    (capIso f i k hk).hom ≫ SSet.homologyMap (next f i) Z k =
      SSetPair.homologyMap (pairStep f i) Z k ≫ (capIso f (i + 1) k hk).hom := by
  have := diskπ_iso f (i + 1) k hk
  apply (cancel_mono ((cappedPair f (i + 1)).homologyπ Z k)).mp
  have h := quotient_natural (nextPair f i) k
  change _ = SSet.homologyMap (next f i) Z k ≫ _ at h
  erw [Category.assoc, ← h, ← Category.assoc, capIso_spec, Category.assoc, capIso_spec,
    ← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp, glue_next]

lemma disk_zero_iso (i : ℕ) (z : IsZero ((pair f i).homology Z 0)) :
    IsIso (SSet.homologyMap (disk f i) Z 0) := by
  have z' := z.of_iso (glued f i 0).symm
  have he : Epi (SSet.homologyMap (disk f i) Z 0) :=
    ((cappedPair f i).homology_exact₂ Z 0).epi_f (z'.eq_zero_of_tgt _)
  have := disk_mono f i 0
  exact isIso_of_mono_of_epi _

end CappedTelescope
