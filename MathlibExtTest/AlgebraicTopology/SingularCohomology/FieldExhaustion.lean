/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.FieldExhaustion
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open CategoryTheory Limits Opposite AlgebraicTopology CohomologyExhaustion Topology

noncomputable section

private abbrev H (K : Type) [Field K] (n : ℕ) := singularCohomologyFunctor (AddCommGrpCat.of K) n
private abbrev pt := TopCat.of PUnit.{1}
private def toPt (X : TopCat.{0}) : X ⟶ pt := TopCat.ofHom (ContinuousMap.const _ .unit)
private def atPt {X : TopCat.{0}} (x : X) : pt ⟶ X := TopCat.ofHom (ContinuousMap.const _ x)

private lemma nonzero_point : ∃ c : (H ℂ 0).obj (op pt), c ≠ 0 := by
  let e := singularCohomologyZeroIsoHom (AddCommGrpCat.of ℂ) pt
  let Z := singularIntegralCoefficients.{0}
  let h := singularHomologyFunctorZeroOfTotallyDisconnectedSpace AddCommGrpCat Z pt
  let g := (AddCommGrpCat.uliftZMultiplesAddEquiv (AddCommGrpCat.of ℂ)).symm Complex.I
  let q := h.hom ≫ Sigma.desc (fun _ : pt ↦ g)
  refine ⟨e.inv q, fun he ↦ ?_⟩
  have hq : q = 0 :=
    (ConcreteCategory.bijective_of_isIso e.inv).injective (he.trans (map_zero _).symm)
  have hg := congrArg (fun f ↦ Sigma.ι (fun _ : pt ↦ Z) PUnit.unit ≫ h.inv ≫ f) hq
  have : g = 0 := by simpa [q] using hg
  have hz := congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv (AddCommGrpCat.of ℂ)) this
  simp [g] at hz

private abbrev N := TopCat.of ℕ
private def initialStage (i : ℕ) : Set N := Set.Iic i
private lemma incStages : Monotone initialStage := fun _ _ h ↦ Set.Iic_subset_Iic.mpr h
private lemma finiteCarrier (L : Set N) (hL : IsCompact L) : ∃ i, L ⊆ initialStage i :=
  (isCompact_iff_finite.mp hL).bddAbove

-- Finite initial segments exhaust the discrete naturals. Glue an actual family over ℂ whose
-- restriction to every point, arbitrarily far out, is nonzero. This is not a direct-sum class.
example : ∃ x : (H ℂ 0).obj (op N), ∀ k : ℕ, (H ℂ 0).map (atPt (X := N) k).op x ≠ 0 := by
  obtain ⟨c, hc⟩ := nonzero_point
  let f := H ℂ 0
  let a (i : ℕ) := f.map (toPt (TopCat.of (initialStage i))).op c
  have ha (i j : ℕ) (h : i ≤ j) :
      f.map (TopCat.subspaceInclOfSubset (incStages h)).op (a j) = a i :=
    (ConcreteCategory.congr_hom (f.map_comp (toPt _).op _) c).symm
  obtain ⟨x, hx, _⟩ := existsUnique_restrictions ℂ initialStage incStages finiteCarrier 0 a ha
  refine ⟨x, fun k he ↦ hc ?_⟩
  let y : initialStage k := ⟨k, show k ≤ k from le_rfl⟩
  let ev := f.map (atPt (X := TopCat.of (initialStage k)) y).op
  have hv := congrArg ev (hx k)
  have h₁ : ev (f.map (TopCat.subspaceIncl (initialStage k)).op x) = f.map (atPt (X := N) k).op x :=
    (ConcreteCategory.congr_hom (f.map_comp _ _) x).symm
  have h₂ : ev (a k) = c := by
    trans f.map (𝟙 (op pt)) c
    · exact (ConcreteCategory.congr_hom (f.map_comp _ _) c).symm
    · rw [f.map_id]; rfl
  exact h₂.symm.trans (hv.symm.trans (h₁.trans he))

-- A positive-degree test with no finite-generation assumptions: pull back an arbitrary stage
-- family on slices of a countable disjoint union and evaluate its glued class on one slice.
private abbrev slices (Y : TopCat.{0}) := TopCat.of (ℕ × Y)
private def block (Y : TopCat.{0}) (i : ℕ) : Set (slices Y) := {p | p.1 < i}
private lemma block_mono (Y : TopCat.{0}) : Monotone (block Y) :=
  fun _ _ h _ hx ↦ lt_of_lt_of_le hx h
private lemma block_compact (Y : TopCat.{0}) (L : Set (slices Y)) (hL : IsCompact L) :
    ∃ i, L ⊆ block Y i := by
  obtain ⟨i, hi⟩ := (isCompact_iff_finite.mp (hL.image continuous_fst)).bddAbove
  exact ⟨i + 1, fun p hp ↦ Nat.lt_succ_of_le (hi (Set.mem_image_of_mem Prod.fst hp))⟩

private abbrev blockSystem (Y : TopCat.{0}) := restrictionSystem (ZMod 3) (block Y) (block_mono Y) 2
private def slice (Y : TopCat.{0}) (i : ℕ) : Y ⟶ slices Y :=
  TopCat.ofHom ⟨fun y ↦ (i, y), continuous_const.prodMk continuous_id⟩
private def finiteSlice (Y : TopCat.{0}) (i : ℕ) : Y ⟶ TopCat.of (block Y (i + 1)) :=
  TopCat.ofHom ⟨fun y ↦ ⟨(i, y), Nat.lt_succ_self i⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩

example (Y : TopCat.{0}) (c : ↥(limit (blockSystem Y))) (i : ℕ) :
    let e := restrictionIso (ZMod 3) (block Y) (block_mono Y) (block_compact Y) 2
    (H (ZMod 3) 2).map (slice Y i).op (e.inv c) =
      (H (ZMod 3) 2).map (finiteSlice Y i).op (limit.π (blockSystem Y) (op (i + 1)) c) := by
  intro e
  let f := H (ZMod 3) 2
  let j := TopCat.subspaceIncl (X := slices Y) (block Y (i + 1))
  let p := finiteSlice Y i
  have h := ConcreteCategory.congr_hom
    (restrictionIso_π (ZMod 3) (block Y) (block_mono Y) (block_compact Y) 2 (i + 1)) (e.inv c)
  have eqv : f.map j.op (e.inv c) = limit.π (blockSystem Y) (op (i + 1)) c := by
    refine h.symm.trans ?_
    exact congrArg (limit.π (blockSystem Y) (op (i + 1))).hom
      (ConcreteCategory.congr_hom e.inv_hom_id c)
  exact (ConcreteCategory.congr_hom (f.map_comp j.op p.op) (e.inv c)).trans
    (congrArg (f.map p.op).hom eqv)


-- Exhaust by all finite-dimensional skeleta, not by finite subcomplexes. No bound on the
-- number of cells in a dimension is assumed. Check an arbitrary transition on the limit.
example (X : TopCat.{0}) [T2Space X] [CWComplex (Set.univ : Set X)] (n i j : ℕ) (hij : i ≤ j)
    (a : (H ℚ n).obj (op X)) :
    let U := (Set.univ : Set X)
    let B (k : ℕ) := RelCWComplex.skeleton U k
    let m : Monotone (fun k ↦ (B k : Set X)) :=
      fun _ _ h ↦ RelCWComplex.skeleton_mono (by exact_mod_cast h)
    let e := cwRestrictionIso ℚ B m (RelCWComplex.iUnion_skeleton_eq_complex (C := U)) n
    (H ℚ n).map (TopCat.subspaceInclOfSubset (X := X) (m hij)).op
      (limit.π (restrictionSystem ℚ _ m n) (op j) (e.hom a)) =
      (H ℚ n).map (TopCat.subspaceIncl (X := X) (B i : Set X)).op a := by
  intro U B m e
  let F := restrictionSystem ℚ _ m n
  exact (ConcreteCategory.congr_hom (limit.w F (homOfLE hij).op) (e.hom a)).trans
    (ConcreteCategory.congr_hom
      (cwRestrictionIso_π ℚ B m (RelCWComplex.iUnion_skeleton_eq_complex (C := U)) n i) a)

end
