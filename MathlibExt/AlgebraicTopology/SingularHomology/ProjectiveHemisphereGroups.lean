/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.RealProjectivePuncture
public import MathlibExt.Topology.Homotopy.ProjectiveHemisphere
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.IntegralGroups
import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanLocal
import MathlibExt.AlgebraicTopology.SingularHomology.Local
import MathlibExt.Topology.Compactification.OnePoint.ProjectiveLineHomeomorph
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Tactic

/-! # The singular homology groups of the projective hemispheres

Hatcher, *Algebraic Topology*, Example 2.42, p. 144, gives these groups for real
projective space. Here the groups are computed in the existing singular-homology functor.
-/
noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits Topology AlgebraicTopology ZeroObject
open scoped LinearAlgebra.Projectivization
namespace EquatorialAntipodes
open RealProjectivePuncture
local notation "P" n => ℙ ℝ (Fin n → ℝ)
private abbrev H (k : ℕ) :=
  (singularHomologyFunctor.{0} AddCommGrpCat.{0} k).obj (AddCommGrpCat.of ℤ)
private abbrev R (k : ℕ) :=
  relativeSingularHomologyFunctor.{0} AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) k
private def pair (d : ℕ) :=
  TopPair.ofSubset (X := TopCat.of (P (d + 1))) ({pole d}ᶜ : Set (P (d + 1)))
private def punctIso (d k : ℕ) : (H k).obj (pair d).snd ≅ (H k).obj (TopCat.of (P d)) := by
  let e := (puncturedEquiv d).symm
  exact singularHomologyℤMapIso k (TopCat.ofHom e.toFun) (TopCat.ofHom e.invFun)
    e.left_inv.some e.right_inv.some
private def localValue (d k : ℕ) : (R k).obj
    (pair d) ≅ if k = d then AddCommGrpCat.of ℤ else 0 := by
  let X := TopCat.of (P (d + 1)); let x : X := pole d
  let c := chartAt (EuclideanSpace ℝ (Fin d)) x
  let p : c.source := ⟨x, mem_chart_source _ _⟩
  let e := c.toHomeomorphSourceTarget
  let f : TopCat.of c.target ⟶ X := (TopCat.isoOfHomeo e.symm).hom ≫ TopCat.subspaceIncl c.source
  have fo : IsOpenEmbedding f :=
    c.open_source.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have eq : f (e p) = x := congrArg Subtype.val (e.symm_apply_apply p)
  let q := puncturedPairMap f (e p) fun _ ↦ fo.injective.ne
  have : IsIso ((R k).map q) := isIso_localSingularHomologyMap_of_isOpenEmbedding
    (AddCommGrpCat.of ℤ) k f fo _ isClosed_singleton
  change localSingularHomology (AddCommGrpCat.of ℤ) k X x ≅ _
  exact eqToIso (congrArg (localSingularHomology (AddCommGrpCat.of ℤ) k X) eq.symm) ≪≫
    (asIso ((R k).map q)).symm ≪≫ openEuclideanLocalHomologyIso _ d k c.open_target (e p)
private def relTop (d : ℕ) : (R d).obj (pair d) ≅ AddCommGrpCat.of ℤ :=
  localValue d d ≪≫ eqToIso (ite_eq_left rfl)
private lemma relZero {d k : ℕ} (ne : k ≠ d) : IsZero ((R k).obj (pair d)) :=
  (isZero_zero _).of_iso (localValue d k ≪≫ eqToIso (ite_eq_right ne))
private def lineValue (k : ℕ) : (H k).obj (TopCat.of (P 2)) ≅
    (if k = 0 ∨ k = 1 then AddCommGrpCat.of ℤ else 0) :=
  (H k).mapIso (TopCat.isoOfHomeo (Projectivization.realProjectiveLineHomeomorphSphere.trans
    Homeomorph.ulift.symm)) ≪≫ singularHomologySphereIntegralIso 1 k ≪≫ eqToIso (by simp)
private lemma punct2Zero {k : ℕ} (h : 2 ≤ k) : IsZero ((H k).obj (pair 2).snd) :=
  (isZero_zero _).of_iso (punctIso 2 k ≪≫ lineValue k ≪≫ eqToIso (ite_eq_right (by omega)))
private abbrev inc (d k : ℕ) := (H k).map (pair d).map
private abbrev bd (d k : ℕ) :=
  (relativeSingularBoundary AddCommGrpCat (AddCommGrpCat.of ℤ) k).app (pair d)
private abbrev seq (d : ℕ) :=
  singularPairShortComplex_shortExact AddCommGrpCat (AddCommGrpCat.of ℤ) (pair d)

private lemma cyclic_mono {A B : AddCommGrpCat.{0}} (a : A ≃+ ℤ) (b : B ≃+ ℤ) (f : A ⟶ B)
    (hf : f ≠ 0) : Mono f := by
  let g := b.toAddMonoidHom.comp (f.hom.comp a.symm.toAddMonoidHom)
  have read (k : ℤ) : g k = k * g 1 := by
    calc g k = g (k • (1:ℤ)) := congrArg g (by simp)
         _ = _ := (map_zsmul g k 1).trans (zsmul_eq_mul ..)
  have ne : g 1 ≠ 0 := by
    intro z; apply hf; ext v; apply b.injective
    have eq := read (a v); rw [z, mul_zero] at eq
    change b (f (a.symm (a v))) = 0 at eq; rw [a.symm_apply_apply] at eq
    exact eq.trans b.map_zero.symm
  apply (AddCommGrpCat.mono_iff_injective _).mpr; intro v w h
  apply a.injective; apply mul_right_cancel₀ ne
  rw [← read, ← read]; change b (f (a.symm (a v))) = b (f (a.symm (a w)))
  rw [a.symm_apply_apply, a.symm_apply_apply, h]
-- The local boundary in dimension two is between infinite cyclic groups. If it
-- vanished, the first homology of the puncture would inject into a group of order two.
private lemma plane_top_zero : IsZero ((H 2).obj (TopCat.of (P 3))) := by
  let a :=
    ((punctIso 2 1) ≪≫ lineValue 1 ≪≫ eqToIso (ite_eq_left (Or.inr rfl))).addCommGroupIsoToAddEquiv
  obtain ⟨h⟩ := projective_first 2 le_rfl
  have notMono : ¬ Mono (inc 2 1) := by
    intro mono; have i := (AddCommGrpCat.mono_iff_injective _).mp mono
    have bad := h.injective.comp (i.comp a.symm.injective)
    have fin : Finite ℤ := Finite.of_injective _ bad
    exact (not_finite ℤ)
  have ne : bd 2 1 ≠ 0 := fun z ↦ notMono ((seq 2).homology_exact₁ 2 1 rfl |>.mono_g z)
  have mono := cyclic_mono (relTop 2).addCommGroupIsoToAddEquiv a (bd 2 1) ne
  exact ((seq 2).homology_exact₂ 2).isZero_X₂ ((punct2Zero (k := 2) le_rfl).eq_of_src _ _)
    (((seq 2).homology_exact₃ 2 1 rfl).mono_g_iff.mp mono)
private lemma plane_high (k : ℕ) (h : 2 ≤ k) : IsZero ((H k).obj (TopCat.of (P 3))) := by
  rcases eq_or_lt_of_le h with rfl|hh
  · exact plane_top_zero
  · exact ((seq 2).homology_exact₂ k).isZero_X₂ ((punct2Zero h).eq_of_src _ _)
      ((relZero (d := 2) hh.ne').eq_of_tgt _ _)
private def three_top : (H 3).obj (TopCat.of (P 4)) ≅ AddCommGrpCat.of ℤ := by
  let q := singularHomologyPairQuotientMap AddCommGrpCat (AddCommGrpCat.of ℤ) (pair 3) 3
  have z (k : ℕ) (hk : 2 ≤ k) := (plane_high k hk).of_iso (punctIso 3 k)
  have : Mono q := ((seq 3).homology_exact₂ 3).mono_g ((z 3 (by decide)).eq_of_src _ _)
  have : Epi q := ((seq 3).homology_exact₃ 3 2 rfl).epi_f ((z 2 le_rfl).eq_of_tgt _ _)
  have hq : IsIso q := isIso_of_mono_of_epi q
  exact @asIso _ _ _ _ q hq ≪≫ relTop 3
private lemma three_high (k : ℕ) (h : 3 < k) : IsZero ((H k).obj (TopCat.of (P 4))) :=
  ((seq 3).homology_exact₂ k).isZero_X₂ (((plane_high k (by omega)).of_iso
    (punctIso 3 k)).eq_of_src _ _)
    ((relZero (d := 3) h.ne').eq_of_tgt _ _)

private def connectedZero (X : TopCat.{0}) [PathConnectedSpace X] :
    (H 0).obj X ≅ AddCommGrpCat.of ℤ := by
  let f := TopCat.isTerminalPUnit.from X
  have h : IsIso ((H 0).map f) :=
    TopCat.isIso_singularHomologyMap_zero_of_pathConnected f (AddCommGrpCat.of ℤ)
  exact @asIso _ _ _ _ ((H 0).map f) h ≪≫ singularHomologyℤPUnitZeroIso
public def plane_groups (k : ℕ) : singularHomologyℤ k (TopCat.of (P 3)) ≅
    (if k = 0 then AddCommGrpCat.of ℤ else if k = 1 then AddCommGrpCat.of (ZMod 2) else 0) := by
  split_ifs with h0 h1
  · subst k; exact connectedZero (TopCat.of (P 3))
  · subst k; exact (projective_first 2 le_rfl).some.toAddCommGrpIso
  · exact (plane_high k (by omega)).isoZero
public def three_groups (k : ℕ) : singularHomologyℤ k (TopCat.of (P 4)) ≅
    (if k = 0 ∨ k = 3 then AddCommGrpCat.of ℤ else if k = 1 then AddCommGrpCat.of
      (ZMod 2) else 0) := by
  split_ifs with h03 h1
  · by_cases h : k = 0
    · subst k; exact connectedZero (TopCat.of (P 4))
    · obtain rfl := h03.resolve_left h; exact three_top
  · subst k; exact (projective_first 3 (by decide)).some.toAddCommGrpIso
  · by_cases h2 : k = 2
    · subst k; exact (((seq 3).homology_exact₂ 2).isZero_X₂
        ((plane_top_zero.of_iso (punctIso 3 2)).eq_of_src _ _) ((relZero (d :=
          3) (by decide : 2 ≠ 3)).eq_of_tgt _ _)).isoZero
    · exact (three_high k (by omega)).isoZero

end EquatorialAntipodes
end
