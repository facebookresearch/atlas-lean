/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Percolation.LabelledBondPercolation

/-! Regression tests for labelled connectivity, the bond and common-label laws, and the
one-vertex kernel and right Cayley specializations. -/

open MathlibExt.Probability.LabelledBondPercolation
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LabelledBondPercolationTest

-- Label 0 is a loop at `false`; labels 1 and 2 both join `false` and `true`.
private def graph : BondGraph Bool (Fin 3) :=
  ⟨fun e ↦ if e = 0 then s(false, false) else s(false, true)⟩

private lemma loop_ends : graph.ends 0 = s(false, false) := rfl
private lemma left_ends : graph.ends 1 = s(false, true) := rfl
private lemma right_ends : graph.ends 2 = s(false, true) := rfl

private lemma graph_aut_not_move_loop (a : graph.Aut) : a.vertex false ≠ true := by
  intro h
  have he := a.preserves 0
  rw [loop_ends, Sym2.map_mk, h] at he
  change (if a.edge 0 = 0 then s(false, false) else s(false, true)) = s(true, true) at he
  by_cases h0 : a.edge 0 = 0 <;> simp [h0] at he

example : ¬ ∃ a : graph.Aut, a.vertex false = true := by
  rintro ⟨a, ha⟩
  exact graph_aut_not_move_loop a ha

example : graph.QuasiTransitive := by
  let a : graph.Aut := ⟨Equiv.refl _, Equiv.refl _, fun e ↦ by
    change graph.ends e = Sym2.map id (graph.ends e)
    rw [Sym2.map_id, id_eq]⟩
  exact ⟨Finset.univ, fun x ↦ ⟨x, Finset.mem_univ x, a, rfl⟩⟩

private def onlyLoop : Set (Fin 3) := {0}
private def onlyLeft : Set (Fin 3) := {1}
private def onlyRight : Set (Fin 3) := {2}

example : graph.incidentLabels false = Set.univ := by
  ext e
  change false ∈ graph.ends e ↔ e ∈ (Set.univ : Set (Fin 3))
  by_cases h : e = 0 <;> simp [graph, h, Sym2.mem_iff]

example : graph.OpenStep onlyLoop false false :=
  ⟨0, Set.mem_singleton _, loop_ends⟩

private lemma onlyLoop_graph : graph.openGraph onlyLoop = ⊥ := by
  apply le_antisymm _ bot_le
  rw [SimpleGraph.le_iff_adj]
  intro x y h
  obtain ⟨hne, e, he, hend⟩ := (graph.openGraph_adj onlyLoop x y).mp h
  have he0 : e = 0 := Set.mem_singleton_iff.mp he
  have hdiag : (s(x, y) : Sym2 Bool).IsDiag := by
    rw [← hend, he0, loop_ends, Sym2.mk_isDiag_iff]
  exact (hne (Sym2.mk_isDiag_iff.mp hdiag)).elim

example : false ∈ graph.cluster ∅ false := graph.self_mem_cluster ∅ false

example : graph.cluster onlyLoop false = {false} := by
  ext v
  change (graph.openGraph onlyLoop).Reachable false v ↔ v ∈ ({false} : Set Bool)
  rw [onlyLoop_graph, SimpleGraph.reachable_bot, Set.mem_singleton_iff]
  exact eq_comm

-- The parallel bonds give different configurations even though the connectivity graph agrees.
example : onlyLeft ≠ onlyRight := by
  intro h
  have hl : (1 : Fin 3) ∈ onlyLeft := Set.mem_singleton _
  have hr : (1 : Fin 3) ∈ onlyRight := h ▸ hl
  exact (by decide : (1 : Fin 3) ≠ 2) (Set.mem_singleton_iff.mp hr)

example : graph.openGraph onlyLeft = graph.openGraph onlyRight := by
  simp only [BondGraph.openGraph, onlyLeft, onlyRight, Set.image_singleton, left_ends, right_ends]

-- Under the native law, the left-only configuration retains one coordinate and closes the rest.
example (p : unitInterval) :
    (setBernoulli (Set.univ : Set (Fin 3)) p).real {onlyLeft} =
      (p : ℝ) * (1 - (p : ℝ)) ^ ((Set.univ : Set (Fin 3)) \ onlyLeft).ncard := by
  calc
    _ = (p : ℝ) ^ onlyLeft.ncard * (1 - (p : ℝ)) ^ ((Set.univ : Set (Fin 3)) \ onlyLeft).ncard :=
      setBernoulli_real_singleton p (Set.subset_univ _) Set.finite_univ
    _ = _ := by simp only [onlyLeft, Set.ncard_singleton, pow_one]

example : true ∈ graph.cluster onlyLeft false := by
  change (graph.openGraph onlyLeft).Reachable false true
  apply (graph.reachable_iff_openSteps onlyLeft false true).mpr
  exact Relation.ReflTransGen.single ⟨1, Set.mem_singleton _, left_ends⟩

example : graph.ambientDistance false true = 1 := by
  apply SimpleGraph.dist_eq_one_iff_adj.mpr
  exact (graph.openGraph_adj Set.univ false true).mpr
    ⟨by decide, 2, Set.mem_univ _, right_ends⟩

example : graph.intrinsicDistance onlyLoop false true = 0 := by
  rw [BondGraph.intrinsicDistance, onlyLoop_graph, SimpleGraph.dist_bot]

private def draws (e : Fin 3) : unitInterval := if e = 1 then 0 else 1

-- The convention is `≤`, so a draw of exactly zero is retained at `p = 0`.
example : retainedLabels draws 0 = onlyLeft := by
  ext e
  change draws e ≤ (0 : unitInterval) ↔ e ∈ onlyLeft
  have h10 : ¬ (1 : unitInterval) ≤ 0 := by
    change ¬ (1 : ℝ) ≤ 0
    exact not_le_of_gt zero_lt_one
  by_cases h : e = 1 <;> simp [draws, onlyLeft, h, h10]

example {p q : unitInterval} (hpq : p ≤ q) :
    graph.cluster (retainedLabels draws p) false ⊆ graph.cluster (retainedLabels draws q) false :=
  graph.cluster_retainedLabels_mono draws false hpq

-- The traversals by `g` and `g⁻¹` use the very same label, even in a noncommutative group.
example {Γ : Type*} [Group Γ] (S : Finset Γ) (x g : Γ) (hg : g ∈ S) (hgi : g⁻¹ ∈ S) :
    (⟨s(x, x * g), ⟨x, g, hg, rfl⟩⟩ : CayleyLabel S) =
      ⟨s(x * g, x), ⟨x * g, g⁻¹, hgi, by simp [mul_assoc]⟩⟩ :=
  Subtype.ext Sym2.eq_swap

example {Γ : Type*} [Group Γ] (x : Γ) :
    ∃! e : CayleyLabel ({1} : Finset Γ), (cayley ({1} : Finset Γ)).ends e = s(x, x) := by
  simpa only [mul_one] using
    cayley_existsUnique_label ({1} : Finset Γ) x 1 (Finset.mem_singleton_self _)

example {Γ : Type*} [Group Γ] : (cayley ({1} : Finset Γ)).fullGraph = ⊥ := by
  simpa only [cayley_fullGraph, Finset.coe_singleton] using
    (SimpleGraph.mulCayley_singleton_one (M := Γ))

-- A one-coordinate cylinder tests the law itself, not just thresholding a deterministic draw.
example (p : unitInterval) :
    uniformLabelLaw (Fin 3) {u | u 1 ≤ p} = ENNReal.ofReal (p : ℝ) := by
  have h := measurePreserving_eval_infinitePi
    (fun _ : Fin 3 ↦ (volume : Measure unitInterval)) 1
  change uniformLabelLaw (Fin 3) ((Function.eval 1) ⁻¹' Set.Iic p) = _
  rw [uniformLabelLaw, ← Measure.map_apply h.measurable measurableSet_Iic, h.map_eq,
    unitInterval.volume_Iic]

example : graph.LocallyFinite := fun _ ↦ Set.toFinite _

-- An incidence automorphism can genuinely swap the two parallel labels.
private def swapParallel : graph.Aut where
  vertex := Equiv.refl Bool
  edge := Equiv.swap 1 2
  preserves := by
    have h : ∀ e : Fin 3, graph.ends (Equiv.swap 1 2 e) = graph.ends e := by decide
    intro e
    change graph.ends (Equiv.swap 1 2 e) = Sym2.map id (graph.ends e)
    rw [Sym2.map_id]
    exact h e

example : swapParallel.edge 1 = 2 := by decide

example : graph.vertexBoundary {false} = {true} := by
  ext y
  constructor
  · rintro ⟨hy, -⟩
    cases y
    · exact (hy (Finset.mem_singleton_self _)).elim
    · exact Set.mem_singleton _
  · intro hy
    have hy' : y = true := Set.mem_singleton_iff.mp hy
    subst y
    refine ⟨by decide, false, Finset.mem_singleton_self _, ?_⟩
    exact (graph.openGraph_adj Set.univ false true).mpr
      ⟨by decide, 1, Set.mem_univ _, left_ends⟩

private def pointGraph : BondGraph Unit Empty := ⟨Empty.elim⟩

private lemma pointGraph_infiniteClusters (ω : Set Empty) : pointGraph.infiniteClusters ω = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro C ⟨hC, -⟩
  exact hC (Set.toFinite C)

private lemma pointGraph_percolates : pointGraph.percolates = ∅ := by
  ext ω
  simp [BondGraph.percolates, pointGraph_infiniteClusters]

private lemma pointGraph_unique : pointGraph.uniqueInfiniteCluster = ∅ := by
  ext ω
  simp [BondGraph.uniqueInfiniteCluster, pointGraph_infiniteClusters]

example : pointGraph.pc = 1 := by
  have h : {p | 0 < setBernoulli (Set.univ : Set Empty) p pointGraph.percolates} = ∅ := by
    simp [pointGraph_percolates]
  rw [BondGraph.pc, h]
  exact sInf_empty (α := unitInterval)

example : pointGraph.pu = 1 := by
  have h : {p | setBernoulli (Set.univ : Set Empty) p (pointGraph.uniqueInfiniteCluster)ᶜ = 0} =
      ∅ := by
    simp [pointGraph_unique]
  rw [BondGraph.pu, h]
  exact sInf_empty (α := unitInterval)

private lemma pointGraph_twoPoint (p : unitInterval) : pointGraph.twoPoint p () () = 1 := by
  have h : {ω | () ∈ pointGraph.cluster ω ()} = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ pointGraph.self_mem_cluster ω ()
  rw [BondGraph.twoPoint, h, measure_univ, ENNReal.toReal_one]

private lemma pointGraph_hasKernel_id (p : unitInterval) :
    pointGraph.HasKernel p (ContinuousLinearMap.id ℂ (ComplexL2 Unit)) := by
  apply (pointGraph.hasKernel_iff p _).mpr
  intro x y
  cases x
  cases y
  rw [ContinuousLinearMap.id_apply, lp.single_apply_self, pointGraph_twoPoint, Complex.ofReal_one]

example (p : unitInterval) : pointGraph.operatorNorm p = 1 := by
  apply le_antisymm
  · calc
      _ ≤ ENNReal.ofReal ‖ContinuousLinearMap.id ℂ (ComplexL2 Unit)‖ := by
        apply sInf_le
        exact ⟨_, pointGraph_hasKernel_id p, rfl⟩
      _ ≤ 1 := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := ComplexL2 Unit))
  · apply le_sInf
    rintro r ⟨T, hT, rfl⟩
    let v : ComplexL2 Unit := lp.single 2 () 1
    have hv : ‖v‖ = 1 := by
      rw [show v = lp.single 2 () (1 : ℂ) from rfl, lp.norm_single (by norm_num), norm_one]
    have hTv : (T v) () = 1 := by
      simpa only [v, pointGraph_twoPoint, Complex.ofReal_one] using
        (pointGraph.hasKernel_iff p T).mp hT () ()
    have h₁ : 1 ≤ ‖T v‖ := by
      simpa only [hTv, norm_one] using lp.norm_apply_le_norm (by norm_num) (T v) ()
    have h₂ := h₁.trans (T.le_opNorm v)
    rw [hv, mul_one] at h₂
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h₂

example : pointGraph.p₂ = 1 := by
  change sSup {p | pointGraph.OperatorBounded p} = ⊤
  exact top_unique (le_sSup ⟨_, pointGraph_hasKernel_id 1⟩)

example {Γ : Type*} [Group Γ] [Subsingleton Γ] : RightFolner Γ :=
  (rightFolner_iff_isAmenable Γ).mpr (isAmenable_of_subsingleton Γ)

example : ¬ RightFolner (FreeGroup (Fin 2)) := by
  intro h
  exact not_isAmenable_of_freeGroupRankTwo_embedding (MonoidHom.id _) Function.injective_id
    ((rightFolner_iff_isAmenable _).mp h)

-- With all bonds retained on the complete graph on ℕ, a kernel column would be all ones.
private def completeGraph : BondGraph ℕ (Sym2 ℕ) := ⟨id⟩

private lemma completeGraph_twoPoint_one (x y : ℕ) : completeGraph.twoPoint 1 x y = 1 := by
  have h : y ∈ completeGraph.cluster Set.univ x := by
    change (completeGraph.openGraph Set.univ).Reachable x y
    apply (completeGraph.reachable_iff_openSteps Set.univ x y).mpr
    exact Relation.ReflTransGen.single ⟨s(x, y), Set.mem_univ _, rfl⟩
  have h' : (Set.univ : Set (Sym2 ℕ)) ∈ {ω | y ∈ completeGraph.cluster ω x} := h
  rw [BondGraph.twoPoint, setBernoulli_one, Measure.dirac_apply_of_mem h', ENNReal.toReal_one]

private lemma completeGraph_not_operatorBounded : ¬ completeGraph.OperatorBounded 1 := by
  rintro ⟨T, hT⟩
  let v : ComplexL2 ℕ := T (lp.single 2 0 (1 : ℂ))
  have hv (i : ℕ) : v i = 1 := by
    simpa only [v, completeGraph_twoPoint_one, Complex.ofReal_one] using
      (completeGraph.hasKernel_iff 1 T).mp hT i 0
  have hs := (lp.memℓp v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have ht : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [hv, norm_one, Real.one_rpow] using hs.tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

example : completeGraph.operatorNorm 1 = ⊤ :=
  completeGraph.operatorNorm_eq_top_of_not_bounded 1 completeGraph_not_operatorBounded

private lemma completeGraph_boundary_infinite (A : Finset ℕ) (hA : A.Nonempty) :
    (completeGraph.vertexBoundary A).Infinite := by
  obtain ⟨x, hx⟩ := hA
  apply A.finite_toSet.infinite_compl.mono
  intro y hy
  change y ∉ A at hy
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  exact ⟨hy, x, hx, (completeGraph.openGraph_adj Set.univ x y).mpr
    ⟨hxy, s(x, y), Set.mem_univ _, rfl⟩⟩

example : completeGraph.vertexExpansion = 0 := by
  have h : {r : ℝ | ∃ A : Finset ℕ, A.Nonempty ∧
      r = (completeGraph.vertexBoundary A).ncard / (A.card : ℝ)} = {0} := by
    ext r
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨A, hA, rfl⟩
      rw [(completeGraph_boundary_infinite A hA).ncard, Nat.cast_zero, zero_div]
    · rintro rfl
      refine ⟨{0}, Finset.singleton_nonempty _, ?_⟩
      rw [(completeGraph_boundary_infinite {0} (Finset.singleton_nonempty _)).ncard,
        Nat.cast_zero, zero_div]
  rw [BondGraph.vertexExpansion, h, csInf_singleton]

end LabelledBondPercolationTest
