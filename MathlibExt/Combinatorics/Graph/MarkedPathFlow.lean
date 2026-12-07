/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.Option
public import MathlibExt.Combinatorics.Graph.ArcNetworkDAGDecomposition
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Marked paths in decompositions of an arc flow

A decomposition accounts for the load of each labeled arc, but a walk's contribution to the
marked weight is its coefficient just once, no matter how many marked arcs it traverses.
A strict vertex rank makes all walks in a decomposition paths. Mixing two decompositions uses
both families of walks and rescales their coefficients; it need not pair up their members.

Source: H. Zheng, C. Ma and C. Kingsford (2022), §2.4.1, Theorem 1,
<https://doi.org/10.1089/cmb.2021.0444>.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Graph.ArcNetwork

variable {V E : Type*} [DecidableEq E]

/-- **Weight meeting a marked set.** For a finite family of arc lists with real coefficients,
add the coefficient of each list containing at least one marked arc. -/
noncomputable def markedPathWeight {I : Type*} [Fintype I] (M : Finset E)
    (p : I → List E) (w : I → ℝ) : ℝ :=
  ∑ i, w i * (if (p i).any (fun e => decide (e ∈ M)) then 1 else 0)

/-- **Attainable marked weights.** A real number is attainable at the prescribed arc loads `x`
if a finite family of walks from `s` to `t` has nonnegative coefficients, has traversal-count
volume `x` on every labeled arc, and has that marked weight. The family may be empty. -/
def attainableMarkedWeights (tail head : E → V) (s t : V) (x : E → ℝ) (M : Finset E) : Set ℝ :=
  {z | ∃ (I : Type) (inst : Fintype I) (p : I → List E) (w : I → ℝ),
    letI : Fintype I := inst
    (∀ i, IsArcWalk tail head s t (p i)) ∧ (∀ i, 0 ≤ w i) ∧
      edgeVolume p w = x ∧ markedPathWeight M p w = z}

/-- **Arc membership in a ranked network.** When a natural-number rank strictly increases
along every arc, the traversal volume on an arc is the sum of the coefficients of walks
containing that arc, even when two different labels have the same endpoints. -/
theorem edgeVolume_eq_sum_mem_of_rank {I : Type*} [Fintype I] {tail head : E → V}
    {s t : V} {p : I → List E} (hw : ∀ i, IsArcWalk tail head s t (p i))
    (rank : V → ℕ) (hr : ∀ e, rank (tail e) < rank (head e)) (w : I → ℝ) (e : E) :
    edgeVolume p w e = ∑ i, if e ∈ p i then w i else 0 := by
  unfold edgeVolume
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : e ∈ p i
  · simp [h, List.count_eq_one_of_mem ((hw i).nodup_of_rank rank hr) h]
  · simp [h, List.count_eq_zero_of_not_mem h]

/-- **Load of a single marked arc.** In a ranked network every attainable marked weight is
at least the load of each marked label. This is a bound for each label, not their sum. -/
theorem load_le_of_mem_attainableMarkedWeights {tail head : E → V} {s t : V} {x : E → ℝ}
    {M : Finset E} {z : ℝ} (hz : z ∈ attainableMarkedWeights tail head s t x M)
    (rank : V → ℕ) (hr : ∀ e, rank (tail e) < rank (head e)) {e : E} (he : e ∈ M) : x e ≤ z := by
  obtain ⟨I, inst, p, w, hp, hw, hx, rfl⟩ := hz
  let _ : Fintype I := inst
  rw [← hx, edgeVolume_eq_sum_mem_of_rank hp rank hr]
  unfold markedPathWeight
  apply Finset.sum_le_sum
  intro i _
  by_cases hmem : e ∈ p i
  · have hh : (p i).any (fun j => decide (j ∈ M)) = true :=
      List.any_eq_true.mpr ⟨e, hmem, by simp [he]⟩
    simp [hmem, hh]
  · rw [ite_eq_right hmem]
    split_ifs
    · simpa only [mul_one] using hw i
    · simp

private theorem sum_mix {I J A : Type*} [Fintype I] [Fintype J]
    (p : I → A) (r : J → A) (w : I → ℝ) (y : J → ℝ) (a b : ℝ) (c : A → ℝ) :
    (∑ i : I ⊕ J, Sum.elim (fun j => a * w j) (fun j => b * y j) i * c (Sum.elim p r i)) =
      a * (∑ i, w i * c (p i)) + b * (∑ j, y j * c (r j)) := by
  simp [Fintype.sum_sum_type, Finset.mul_sum, mul_assoc]

/-- **Interpolation of marked weight.** For any fixed real arc loads, terminals and marking,
the weights attained by nonnegative finite walk decompositions form a convex subset of `ℝ`. -/
theorem convex_attainableMarkedWeights (tail head : E → V) (s t : V) (x : E → ℝ) (M : Finset E) :
    Convex ℝ (attainableMarkedWeights tail head s t x M) := by
  rintro u ⟨I, fI, p, w, hp, hw, hxp, hu⟩ v ⟨J, fJ, r, y, hr, hy, hxr, hv⟩ a b ha hb hab
  let _ : Fintype I := fI
  let _ : Fintype J := fJ
  let z : I ⊕ J → ℝ := Sum.elim (fun i => a * w i) (fun j => b * y j)
  refine ⟨I ⊕ J, inferInstance, Sum.elim p r, z, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact hp i
    · exact hr j
  · rintro (i | j)
    · exact mul_nonneg ha (hw i)
    · exact mul_nonneg hb (hy j)
  · funext e
    calc
      edgeVolume (Sum.elim p r) z e = a * edgeVolume p w e + b * edgeVolume r y e :=
        sum_mix p r w y a b (fun l => (l.count e : ℝ))
      _ = x e := by rw [hxp, hxr, ← add_mul, hab, one_mul]
  · change markedPathWeight M (Sum.elim p r) z = a * u + b * v
    rw [← hu, ← hv]
    exact sum_mix p r w y a b (fun l => if l.any (fun e => decide (e ∈ M)) then 1 else 0)

/-- **Redirected arc head.** Marked labels enter the new vertex `none`; every other label
still enters its old head, embedded by `some`. The arc type is unchanged. -/
def redirectedHead (M : Finset E) (head : E → V) (e : E) : Option V :=
  if e ∈ M then none else some (head e)

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- **Marked weight is at most source outflow.** In a decomposition into walks with distinct
fixed endpoints, the weight of walks meeting any marking is at most the net outflow at the
source. This bound does not require acyclicity. -/
theorem le_outflow_of_mem_attainableMarkedWeights {tail head : E → V} {s t : V} {x : E → ℝ}
    {M : Finset E} {z : ℝ} (hz : z ∈ attainableMarkedWeights tail head s t x M) (hst : s ≠ t) :
    z ≤ -((incidenceMatrix tail head).mulVec x s) := by
  obtain ⟨I, inst, p, w, hp, hw, hx, rfl⟩ := hz
  let _ : Fintype I := inst
  have hb := incidenceMatrix_mulVec_edgeVolume (orig := fun _ : I => s)
    (dest := fun _ : I => t) hp w s
  have hs : (incidenceMatrix tail head).mulVec x s = -(∑ i, w i) := by
    simpa [hx, hst.symm, Finset.sum_neg_distrib] using hb
  rw [hs, neg_neg]
  unfold markedPathWeight
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · simp
  · simpa only [mul_zero] using hw i

/-- **Supremal arc flow value.** Take the supremum of the net source outflows of all real
arc flows feasible for the given capacities and terminals. Net outflow is minus the
signed incidence balance. -/
noncomputable def maximumArcFlowValue (tail head : E → V) (cap : E → ℝ) (s t : V) : ℝ :=
  sSup ((fun g : E → ℝ => -((incidenceMatrix tail head).mulVec g s)) ''
    {g | IsArcFeasible tail head cap s t g})

/-- **Attainment of maximum arc flow.** With nonnegative real capacities and distinct
terminals, the supremal net source outflow is the greatest feasible value. -/
theorem isGreatest_maximumArcFlowValue (tail head : E → V) (cap : E → ℝ) (hc : ∀ e, 0 ≤ cap e)
    (s t : V) (hst : s ≠ t) :
    IsGreatest ((fun g : E → ℝ => -((incidenceMatrix tail head).mulVec g s)) ''
      {g | IsArcFeasible tail head cap s t g}) (maximumArcFlowValue tail head cap s t) := by
  obtain ⟨g, hg, hm, _⟩ := arc_max_flow_min_cut tail head cap hc s t hst
  have h : IsGreatest ((fun k : E → ℝ => -((incidenceMatrix tail head).mulVec k s)) ''
      {k | IsArcFeasible tail head cap s t k}) (-((incidenceMatrix tail head).mulVec g s)) := by
    refine ⟨⟨g, hg, rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact hm k hk
  have heq : maximumArcFlowValue tail head cap s t = -((incidenceMatrix tail head).mulVec g s) :=
    IsGreatest.csSup_eq (a := -((incidenceMatrix tail head).mulVec g s)) h
  simpa only [heq] using h

/-- **Maximum flow avoiding marked arcs.** Restrict the arc type, both endpoint maps and the
capacity function to the unmarked labels, keeping the original source and sink. -/
noncomputable def maximumAvoidingFlow (tail head : E → V) (x : E → ℝ) (s t : V) (M : Finset E) :
    ℝ :=
  maximumArcFlowValue (fun e : {i : E // i ∉ M} => tail e.1) (fun e => head e.1)
    (fun e => x e.1) s t

/-- **Maximum first-hit flow.** Redirect every marked label to a fresh sink, keeping each
arc's tail and capacity. The source is the old source, and every old vertex other than the
source is subject to conservation. -/
noncomputable def maximumFirstHitFlow (tail head : E → V) (x : E → ℝ) (s : V) (M : Finset E) :
    ℝ :=
  maximumArcFlowValue (fun e => some (tail e)) (redirectedHead M head) x (some s) none

end MathlibExt.Combinatorics.Graph.ArcNetwork
