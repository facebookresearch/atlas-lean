/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.DiscreteFiberBundle

/-! # Tests of discrete-fiber bundles and changes of sheet labels -/

open Set Function Bundle Topology Filter IsCoveringMap.FiberFamily

noncomputable section
namespace DiscreteFiberBundleTest

-- Both fibers are inhabited, but one has one point and the other two. Even surjectivity
-- and openness of all singleton sets do not give a single model on the disconnected base.
private def twoRanks (i : Fin 3) : Bool := decide (i = 0)

private theorem notCharts (F : Type*) [TopologicalSpace F] [DiscreteTopology F] :
    IsCoveringMap twoRanks ∧ ¬ (∀ b, ∃ t : Trivialization F twoRanks, b ∈ t.baseSet) := by
  refine ⟨.of_discreteTopology _, fun h ↦ ?_⟩
  obtain ⟨t, ht⟩ := h false; obtain ⟨s, hs⟩ := h true
  have eq := (t.preimageSingletonHomeomorph ht).toEquiv.trans
    (s.preimageSingletonHomeomorph hs).toEquiv.symm
  have one (y : twoRanks ⁻¹' {true}) : y.val = 0 := by
    simpa only [twoRanks, decide_eq_true_eq] using (show twoRanks y.val = true from y.2)
  let a : twoRanks ⁻¹' {false} := ⟨1, rfl⟩
  let b : twoRanks ⁻¹' {false} := ⟨2, rfl⟩
  have e := congrArg Subtype.val (eq.injective (Subtype.ext ((one (eq a)).trans (one (eq b)).symm)))
  exact (by decide : (1 : Fin 3) ≠ 2) e

-- The two ranks really do separate the base into different clopen bundle loci.
example : sheetStratum twoRanks true = {true} ∧ sheetStratum twoRanks false = {false} := by
  have ne : Cardinal.mk (twoRanks ⁻¹' {false}) ≠ Cardinal.mk (twoRanks ⁻¹' {true}) := by
    intro h
    have : DiscreteTopology (twoRanks ⁻¹' {true}) := inferInstance
    have charts := (IsCoveringMap.discreteCharts_iff (p := twoRanks) (F := twoRanks ⁻¹' {true})).mpr
      ⟨.of_discreteTopology _, fun b ↦ by cases b <;> simp [h]⟩
    exact (notCharts (twoRanks ⁻¹' {true})).2 charts
  constructor <;> ext b <;> cases b <;> simp [sheetStratum, ne, ne.symm]

-- The everywhere-empty covering supports an actual bundle with empty model fiber.
private def nowhere : Fin 0 → Bool := Fin.elim0
attribute [local instance] IsCoveringMap.FiberFamily.topology

example : Nonempty (FiberBundle (Fin 0) (fun b ↦ nowhere ⁻¹' {b})) := by
  apply Nonempty.intro; apply bundle (.of_isEmpty nowhere); intro b
  exact Cardinal.mk_congr_lift (Equiv.equivOfIsEmpty _ _)

-- An infinite-sheet trivial bundle can have changes of global chart that are locally
-- constant in each label but nowhere constant near the all-false base point as permutations.
private abbrev Base := ℕ → Bool
private abbrev Label := ℕ × Bool
private def twist (z : Base × Label) : Base × Label :=
  (z.1, z.2.1, xor z.2.2 (z.1 z.2.1))

private theorem continuous_twist : Continuous twist := by
  apply continuous_prod_of_discrete_right.mpr; intro i
  change Continuous (fun x : Base ↦ (x, i.1, xor i.2 (x i.1)))
  exact continuous_id.prodMk (continuous_const.prodMk
    ((continuous_of_discreteTopology (f := xor i.2)).comp (continuous_apply i.1)))

private def flipChart : Trivialization Label (Prod.fst : Base × Label → Base) where
  toOpenPartialHomeomorph := Homeomorph.toOpenPartialHomeomorph
    (show (Base × Label) ≃ₜ (Base × Label) from
    { toFun := twist, invFun := twist
      left_inv := by rintro ⟨b, n, i⟩; cases i <;> cases h : b n <;> simp [twist, h]
      right_inv := by rintro ⟨b, n, i⟩; cases i <;> cases h : b n <;> simp [twist, h]
      continuous_toFun := continuous_twist, continuous_invFun := continuous_twist })
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := by simp
  proj_toFun _ _ := rfl

private def stdChart : Trivialization Label (Prod.fst : Base × Label → Base) where
  toOpenPartialHomeomorph := (Homeomorph.refl _).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := by simp
  proj_toFun _ _ := rfl

private def incl (b : Base) : (stdChart.baseSet ∩ flipChart.baseSet : Set Base) :=
  ⟨b, trivial, trivial⟩

private abbrev Overlap := (stdChart.baseSet ∩ flipChart.baseSet : Set Base)

example : (∀ i, IsLocallyConstant fun b : Overlap ↦ stdChart.coordChange flipChart b i) ∧
    ¬ IsLocallyConstant (fun b : Overlap ↦
      (stdChart.coordChangeHomeomorph flipChart b.2.1 b.2.2).toEquiv) := by
  refine ⟨stdChart.isLocallyConstant_sheetPermutation_apply flipChart, fun h ↦ ?_⟩
  have hh := h.comp_continuous (show Continuous incl from continuous_id.subtype_mk _)
  let zero : Base := fun _ ↦ false
  let pulse (n : ℕ) : Base := fun k ↦ decide (n = k)
  have tend : Tendsto pulse atTop (𝓝 zero) := tendsto_pi_nhds.mpr fun k ↦
    tendsto_const_nhds.congr' ((eventually_ne_atTop k).mono (fun n hn ↦ by simp [pulse, zero, hn]))
  obtain ⟨n, hn⟩ := (tend.eventually (hh.eventually_eq zero)).exists
  have e := congrArg (fun f : Equiv.Perm Label ↦ (f (n, false)).2) hn
  change xor false (decide (n = n)) = xor false false at e
  simp at e

end DiscreteFiberBundleTest
