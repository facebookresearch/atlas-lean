/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.AxisTorusCoordinates
public import MathlibExt.AlgebraicTopology.SingularHomology.AxisPowerLocal
public import MathlibExt.Topology.Homotopy.AxisPowerFrame
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Tactic

/-! # Singular homology of the torus with powers imposed on its coordinate circles -/
noncomputable section
open Set CategoryTheory CategoryTheory.Limits Topology AlgebraicTopology TopPair Function ZeroObject
namespace AxisPowerTorus
local notation "axes" => CyclicWedgeCover.base (0 : UnitAddCircle)

private abbrev H (k : ℕ) :=
  (singularHomologyFunctor.{0} AddCommGrpCat.{0} k).obj (AddCommGrpCat.of ℤ)
private abbrev R (k : ℕ) :=
  relativeSingularHomologyFunctor.{0} AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) k
private def P (m n : ℕ) := excisionTarget (TopCat.of (Space m n)) {project m n center}ᶜ
private def T := excisionTarget (TopCat.of (UnitAddCircle × UnitAddCircle)) {center}ᶜ
private def rel (k : ℕ) (p : TopPair) :=
  singularHomologyPairQuotientMap AddCommGrpCat (AddCommGrpCat.of ℤ) p k
private def inc (k : ℕ) (p : TopPair) := (H k).map p.map
private theorem unit_project : IsIso (TopCat.ofHom (project 1 1)) := by
  apply (TopCat.isIso_iff_isHomeomorph _).mpr; apply isHomeomorph_iff_isQuotientMap_injective.mpr
  refine ⟨quotient_map .., fun x y h ↦ ?_⟩; rcases (project_eq ..).mp h with e | ⟨_, _, hx, hy⟩
  · exact e
  · exact Prod.ext (by simpa only [one_smul] using hx) (by simpa only [one_smul] using hy)
private theorem unit_read : IsIso (TopCat.ofHom (readPowers 1 1)) := by
  have := unit_project
  apply IsIso.of_isIso_fac_left (f := TopCat.ofHom (project 1 1)) (h := 𝟙 _)
  apply TopCat.hom_ext; ext1 p
  exact (readPowers_project 1 1 p).trans (Prod.ext (one_smul _ _) (one_smul _ _))
private lemma frameHE_iso {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    IsIso ((H k).map (TopCat.ofHom (puncturedFrame hm hn))) := by
  obtain ⟨r, l, ⟨h⟩⟩ := punctured_retract hm hn
  have ll : r.comp (puncturedFrame hm hn) = ContinuousMap.id axes := ContinuousMap.ext (fun a ↦ l a)
  let e : ContinuousMap.HomotopyEquiv axes (P m n).snd := {
    toFun := puncturedFrame hm hn, invFun := r,
    left_inv := ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id _)).cast ll.symm rfl⟩,
    right_inv := ⟨h.toHomotopy.symm⟩}
  have hi : IsIso ((singularHomologyℤTheory.obj.H (k:ℤ)).map (TopCat.ofHom
    (puncturedFrame hm hn))) :=
    (HomologyPretheory.absoluteIsoOfHomotopyEquiv singularHomologyℤTheory.obj (X := TopCat.of axes)
      (Y := (P m n).snd) e (k:ℤ)).isIso_hom
  exact (NatIso.isIso_map_iff (singularHomologyNatToIntIso _ _ k) _).mp hi
private lemma sub_high {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ) (hk : 2 ≤ k) :
    IsZero ((H k).obj (P m n).snd) := by
  have := frameHE_iso hm hn k
  exact (frame_high k hk).of_iso (asIso ((H k).map (TopCat.ofHom (puncturedFrame hm hn)))).symm
private lemma square_frame {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    (H k).map (TopCat.ofHom (puncturedFrame hm hn)) ≫ inc k (P m n) ≫ (H k).map (TopCat.ofHom
      (readPowers m n)) =
      (H k).map (TopCat.ofHom (ContinuousMap.subtypeVal axes)) := by
  have eq : TopCat.ofHom (puncturedFrame hm hn) ≫ (P m n).map ≫ TopCat.ofHom
    (readPowers m n) = TopCat.ofHom (ContinuousMap.subtypeVal axes) := by
    apply TopCat.hom_ext; ext1 z
    exact (congrArg (readPowers m n) (puncturedFrame_val hm hn z)).trans (readPowers_frame hm hn z)
  exact (congrArg (fun f ↦ (H k).map (TopCat.ofHom (puncturedFrame hm hn)) ≫ f)
    ((H k).map_comp (P m n).map (TopCat.ofHom (readPowers m n))).symm).trans <|
    ((H k).map_comp _ _).symm.trans (congrArg (H k).map eq)
private lemma mono_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : Mono (inc 1 (P m n)) := by
  let f := (H 1).map (TopCat.ofHom (puncturedFrame hm hn))
  let r := (H 1).map (TopCat.ofHom (readPowers m n))
  have fi : IsIso f := frameHE_iso hm hn 1
  have bi : IsIso ((H 1).map (TopCat.ofHom (ContinuousMap.subtypeVal axes))) := torus_frame_first
  have l : Mono (f ≫ inc 1 (P m n) ≫ r) :=
    (square_frame hm hn 1).symm ▸
      inferInstanceAs (Mono ((H 1).map (TopCat.ofHom (ContinuousMap.subtypeVal axes))))
  have h' : Mono (inc 1 (P m n) ≫ r) := by
    exact (IsIso.inv_hom_id_assoc f (inc 1 (P m n) ≫ r)) ▸ (inferInstanceAs (Mono (inv f ≫
      (f ≫ inc 1 (P m n) ≫ r))))
  exact mono_of_mono (inc 1 (P m n)) r
-- Above degree one the punctured space has zero homology. In the degree below,
-- inclusion is still injective: reading both circle powers splits the frame coordinates.
private lemma rel_high {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ) (hk : 2 ≤ k) : IsIso (rel k
    (P m n)) := by
  let p :=
    P m n; let seq := singularPairShortComplex_shortExact AddCommGrpCat (AddCommGrpCat.of ℤ) p
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have low : Mono (inc j p) := by
    rcases eq_or_lt_of_le (show 1 ≤ j by omega) with h | h
    · subst j; exact mono_one hm hn
    · exact (sub_high hm hn j (by omega)).mono _
  have hi : inc (j+1) p = 0 := (sub_high hm hn _ hk).eq_of_src _ _
  have : Mono (rel (j+1) p) := (seq.homology_exact₂ (j+1)).mono_g hi
  have zero := (seq.homology_exact₁ (j+1) j rfl).mono_g_iff.mp low
  have : Epi (rel (j+1) p) := (seq.homology_exact₃ (j+1) j rfl).epi_f zero
  exact isIso_of_mono_of_epi _

private lemma unit_low (k : ℕ)
    (hb : IsIso ((H k).map (TopCat.ofHom (ContinuousMap.subtypeVal axes)))) :
    IsIso (inc k (P 1 1)) := by
  let f := (H k).map (TopCat.ofHom (puncturedFrame (m := 1) (n := 1) one_pos one_pos))
  let r := (H k).map (TopCat.ofHom (readPowers 1 1))
  have fi : IsIso f := frameHE_iso one_pos one_pos k
  have topIso := unit_read; have ri : IsIso r := Functor.map_isIso ..
  have c : IsIso (inc k (P 1 1) ≫ r) := IsIso.of_isIso_fac_left (f := f)
    (square_frame one_pos one_pos k)
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ ri c rfl
private lemma path_axes : PathConnectedSpace axes := by
  let x : C(UnitAddCircle, UnitAddCircle × UnitAddCircle) :=
    (ContinuousMap.id _).prodMk (.const _ 0)
  let y : C(UnitAddCircle, UnitAddCircle × UnitAddCircle) :=
    (ContinuousMap.const _ 0).prodMk (.id _)
  have eq : axes = range x ∪ range y := by
    ext ⟨a, b⟩; constructor
    · rintro h; rcases h.symm with h | h
      · exact Or.inl ⟨a, Prod.ext rfl h.symm⟩
      · exact Or.inr ⟨b, Prod.ext h.symm rfl⟩
    · rintro (⟨c, h⟩|⟨c, h⟩)
      · exact Or.inr (congrArg Prod.snd h).symm
      · exact Or.inl (congrArg Prod.fst h).symm
  apply isPathConnected_iff_pathConnectedSpace.mp; rw [eq]
  exact (isPathConnected_range x.continuous).union (isPathConnected_range y.continuous)
    ⟨(0, 0), ⟨0, rfl⟩, ⟨0, rfl⟩⟩
-- With fold orders (1, 1) this is the ordinary torus. Transfer its local pair
-- calculation to all positive fold orders through the common open face.
private lemma unit_rel_one : IsZero ((R 1).obj (P 1 1)) := by
  have := path_axes
  have h₀ : IsIso (inc 0 (P 1 1)) :=
    unit_low 0 (TopCat.isIso_singularHomologyMap_zero_of_pathConnected
    (TopCat.ofHom (ContinuousMap.subtypeVal axes)) (AddCommGrpCat.of ℤ))
  have h₁ : IsIso (inc 1 (P 1 1)) := unit_low 1 torus_frame_first
  let seq := singularPairShortComplex_shortExact AddCommGrpCat (AddCommGrpCat.of ℤ) (P 1 1)
  have zero := (seq.homology_exact₁ 1 0 rfl).mono_g_iff.mp (inferInstanceAs (Mono (inc 0 (P 1 1))))
  have z := (seq.homology_exact₂ 1).epi_f_iff.mp (inferInstanceAs (Epi (inc 1 (P 1 1))))
  exact (seq.homology_exact₃ 1 0 rfl).isZero_X₂ z zero
private lemma rel_one (m n : ℕ) : IsZero ((R 1).obj (P m n)) := by
  obtain ⟨u, _, ui⟩ := local_iso 1 1 center center_off 1
  obtain ⟨v, _, vi⟩ := local_iso m n center center_off 1
  exact (unit_rel_one.of_iso (@asIso _ _ _ _ ((R 1).map u) ui)).of_iso (@asIso _ _ _ _
    ((R 1).map v) vi).symm
private lemma inc_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : IsIso (inc 1 (P m n)) := by
  have := mono_one hm hn
  let seq := singularPairShortComplex_shortExact AddCommGrpCat (AddCommGrpCat.of ℤ) (P m n)
  have : Epi (inc 1 (P m n)) := (seq.homology_exact₂ 1).epi_f ((rel_one m n).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _
private lemma compare {m n : ℕ} {k : ℕ} (f : T ⟶ P m n) (h : Hom.fst f = TopCat.ofHom
    (project m n)) :
    (H k).map (TopCat.ofHom (project m n)) ≫ rel k (P m n) = rel k T ≫ (R k).map f :=
  (congrArg (fun a ↦ (H k).map a ≫ rel k (P m n)) h.symm).trans
    (singularHomologyPairQuotientMap_naturality AddCommGrpCat (AddCommGrpCat.of ℤ) k f).symm
private lemma source_rel (k : ℕ) (hk : 2 ≤ k) : IsIso (rel k T) := by
  obtain ⟨f, h, hi⟩ := local_iso 1 1 center center_off k
  have pi := unit_project
  have hq : IsIso (rel k (P 1 1)) := rel_high one_pos one_pos k hk
  have hi' : IsIso ((R k).map f) := hi
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ hi'
    (IsIso.comp_isIso' (Functor.map_isIso (H k) (TopCat.ofHom (project 1 1))) hq) (compare (k :=
      k) f h).symm

/-- **Folding the coordinate circles induces an isomorphism on second homology.**
For positive $m, n$, the quotient projection from the ordinary two-torus induces an
isomorphism on integral singular homology in every degree at least two.

Source: Derived for the quotient in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 9(d), p. 156. -/
public theorem project_high {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ) (hk : 2 ≤ k) :
    IsIso ((singularHomologyℤFunctor k).map (TopCat.ofHom (project m n))) := by
  obtain ⟨f, h, hi⟩ := local_iso m n center center_off k
  have src := source_rel k hk; have tgt := rel_high hm hn k hk
  have hi' : IsIso ((R k).map f) := hi
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ tgt (IsIso.comp_isIso' src hi') (compare
    (k := k) f h)
private lemma frame_iso {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsIso ((H 1).map (TopCat.ofHom (frame hm hn))) := by
  have fi := frameHE_iso hm hn 1; have ii := inc_one hm hn
  have eq : TopCat.ofHom (puncturedFrame hm hn) ≫ (P m n).map = TopCat.ofHom (frame hm hn) := by
    apply TopCat.hom_ext; ext1 z; exact puncturedFrame_val hm hn z
  have fact :=
    ((H 1).map_comp (TopCat.ofHom (puncturedFrame hm hn)) (P m n).map).symm.trans (congrArg
    (H 1).map eq)
  exact fact ▸ (IsIso.comp_isIso' fi ii)

private lemma square {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    TopCat.ofHom (ContinuousMap.subtypeVal axes) ≫ TopCat.ofHom (project m n) = TopCat.ofHom
      (axesPower m n) ≫ TopCat.ofHom (frame hm hn) := by
  apply TopCat.hom_ext; ext1 z; exact (frame_project hm hn z).symm

/-- **The axis-power quotient preserves torus homology and scales the two loop classes.**
For positive integers $m,n$, integral singular homology is $\mathbb Z$ in degrees zero and
two, $\mathbb Z^2$ in degree one, and zero above degree two. On first homology the projection
multiplies the horizontal coordinate by $m$ and the vertical coordinate by $n$. On second
homology it is an isomorphism.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 9(d), p. 156 for the homology groups. The induced maps are derived here. -/
public theorem homology {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nonempty (singularHomologyℤ 0 (TopCat.of (Space m n)) ≅ AddCommGrpCat.of ℤ) ∧
    (∃ s : singularHomologyℤ 1 (TopCat.of (UnitAddCircle × UnitAddCircle)) ≃+ ℤ × ℤ,
      ∃ t : singularHomologyℤ 1 (TopCat.of (Space m n)) ≃+ ℤ × ℤ,
      (∀ a, s (((singularHomologyℤFunctor 1).map
        (TopCat.ofHom (ContinuousMap.subtypeVal axes))) a) = frameCoordinates a) ∧
      (∀ a, t (((singularHomologyℤFunctor 1).map (TopCat.ofHom
        (frame hm hn))) a) = frameCoordinates a) ∧
      ∀ a, t (((singularHomologyℤFunctor 1).map (TopCat.ofHom (project m n))) a) =
        (m • (s a).1, n • (s a).2)) ∧
    Nonempty (singularHomologyℤ 2 (TopCat.of (Space m n)) ≅ AddCommGrpCat.of ℤ) ∧
    IsIso ((singularHomologyℤFunctor 2).map (TopCat.ofHom (project m n))) ∧
    ∀ k : ℕ, 2 < k → IsZero (singularHomologyℤ k (TopCat.of (Space m n))) := by
  have p₂ := project_high hm hn 2 le_rfl
  let q := TopCat.isTerminalPUnit.from (TopCat.of (Space m n))
  have z : IsIso ((H 0).map q) :=
    TopCat.isIso_singularHomologyMap_zero_of_pathConnected q (AddCommGrpCat.of ℤ)
  refine ⟨⟨@asIso _ _ _ _ ((H 0).map q) z ≪≫ singularHomologyℤPUnitZeroIso⟩, ?_,
    ⟨(asIso ((singularHomologyℤFunctor 2).map (TopCat.ofHom
      (project m n)))).symm ≪≫ torus_two⟩, p₂, ?_⟩
  · have bi : IsIso ((H 1).map (TopCat.ofHom (ContinuousMap.subtypeVal axes))) := torus_frame_first
    have qi := frame_iso hm hn
    let b :=
      (asIso ((H 1).map (TopCat.ofHom (ContinuousMap.subtypeVal axes)))).addCommGroupIsoToAddEquiv
    let f := (asIso ((H 1).map (TopCat.ofHom (frame hm hn)))).addCommGroupIsoToAddEquiv
    refine ⟨b.symm.trans frameCoordinates, f.symm.trans frameCoordinates,
      fun a ↦ congrArg frameCoordinates (b.symm_apply_apply a),
      fun a ↦ congrArg frameCoordinates (f.symm_apply_apply a), ?_⟩
    intro v; obtain ⟨a, rfl⟩ := b.surjective v
    have comm := ((H 1).map_comp (TopCat.ofHom (ContinuousMap.subtypeVal axes))
      (TopCat.ofHom (project m n))).symm.trans <|
      (congrArg (H 1).map (square hm hn)).trans ((H 1).map_comp _ _)
    have e : (H 1).map (TopCat.ofHom (project m n)) (b a) = f ((H 1).map (TopCat.ofHom
      (axesPower m n)) a) :=
      ConcreteCategory.congr_hom comm a
    change frameCoordinates (f.symm ((H 1).map (TopCat.ofHom (project m n)) (b a))) = (m •
      (frameCoordinates (b.symm (b a))).1, n • (frameCoordinates (b.symm (b a))).2)
    rw [e, b.symm_apply_apply, f.symm_apply_apply]; exact frame_powers ..
  · intro k hk; have := project_high hm hn k hk.le
    exact (torus_high k hk).of_iso (asIso ((singularHomologyℤFunctor k).map (TopCat.ofHom
      (project m n)))).symm

end AxisPowerTorus
end
