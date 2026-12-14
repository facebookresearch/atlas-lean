/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Testing completeness with contractions on small closed orbits

A missing boundary point can be approached by a sequence for which moving one step
forward shrinks every pairwise distance by a prescribed factor. Apply this observation
to the completion: the range is closed back in the original space, since no subsequence
can converge there. The shift has no fixed point. Thus testing a fixed Lipschitz factor
on small closed countable subspaces already detects completeness.
-/

public section

open Metric Set Filter Topology Function UniformSpace
open scoped NNReal

namespace Metric

variable {X : Type*} [MetricSpace X]

/-- **A contracting sequence approaching a missing boundary point.**
In a metric space, let $z$ lie in the closure of a set $s$ but not in $s$. For any $0<K<1$ and
$D>0$, there is an injective sequence in $s$ tending to $z$, with every pair less than $D$ apart.
Moving both indices one step forward multiplies their distance by at most $K$.

Source: proved here. -/
theorem exists_contracting_sequence_to_boundary {s : Set X} {z : X} (hz : z ∈ closure s)
    (hn : z ∉ s) {K D : ℝ} (hK : 0 < K) (hK' : K < 1) (hD : 0 < D) :
    ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Injective u ∧ Tendsto u atTop (𝓝 z) ∧
      (∀ i j, dist (u i) (u j) < D) ∧
      ∀ i j, dist (u (i+1)) (u (j+1)) ≤ K * dist (u i) (u j) := by
  let r := K/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r < 1 := by dsimp [r]; linarith
  obtain ⟨a,ha,ha'⟩ := mem_closure_iff.mp hz (D/2) (half_pos hD)
  have step (x : s) : ∃ y : s, dist (y:X) z < r * dist (x:X) z := by
    have hx : (x:X) ≠ z := fun h ↦ hn (h ▸ x.property)
    obtain ⟨y,hy,hh⟩ := mem_closure_iff.mp hz _ (mul_pos hr (dist_pos.mpr hx))
    exact ⟨⟨y,hy⟩,by rwa [dist_comm]⟩
  choose f hf using step
  let v : ℕ → s := Nat.rec ⟨a,ha⟩ (fun _ b ↦ f b)
  let u (n : ℕ) : X := (v n).val
  let R (n : ℕ) := dist (u n) z
  have pos (n) : 0 < R n := dist_pos.mpr (fun h ↦ hn (h ▸ (v n).property))
  have shrink (n) : R (n+1) < r * R n := hf (v n)
  have anti : StrictAnti R := strictAnti_nat_of_succ_lt (fun n ↦
    (shrink n).trans (mul_lt_of_lt_one_left (pos n) hr'))
  have pair (i j) : dist (u i) (u j) ≤ R i + R j := dist_triangle_right _ _ z
  have h₀ : R 0 < D/2 := by change dist a z < _; rwa [dist_comm]
  have forward {i j : ℕ} (hij : i < j) : dist (u (i+1)) (u (j+1)) ≤ K * dist (u i) (u j) := by
    have hj : R j ≤ r * R i := (anti.antitone hij).trans (shrink i).le
    have hlow := dist_triangle (u i) (u j) z
    change R i ≤ dist (u i) (u j) + R j at hlow
    have hnew := pair (i+1) (j+1)
    have hj' := anti.antitone (Nat.succ_le_succ hij.le)
    have half : R j ≤ (1/2:ℝ) * R i := hj.trans (mul_le_mul_of_nonneg_right
      (show r ≤ (1/2:ℝ) by dsimp [r]; linarith) (pos i).le)
    have low : R i / 2 ≤ dist (u i) (u j) := by linarith only [hlow,half]
    calc dist (u (i+1)) (u (j+1)) ≤ 2 * R (i+1) := by linarith only [hnew,hj']
         _ ≤ K * (R i / 2) := by have H := (shrink i).le; dsimp [r] at H; linarith
         _ ≤ K * dist (u i) (u j) := mul_le_mul_of_nonneg_left low hK.le
  refine ⟨u,fun n ↦ (v n).property,fun i j h ↦ anti.injective (congrArg (dist · z) h),?_,?_,?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const (R 0)
    rw [zero_mul] at H
    exact squeeze_zero (fun n ↦ (pos n).le) (fun n ↦ le_geom hr.le n (fun k _ ↦ (shrink k).le)) H
  · intro i j; have A := anti.antitone (Nat.zero_le i); have B := anti.antitone (Nat.zero_le j)
    linarith only [pair i j,A,B,h₀]
  · intro i j; rcases lt_trichotomy i j with h | rfl | h
    · exact forward h
    · simp
    · simpa only [dist_comm (u (j+1)) (u (i+1)),dist_comm (u j) (u i)] using forward h

/-- **An incomplete metric space contains an arbitrarily small closed contracting orbit.**
For every positive $D$ and $0<K<1$ there is a closed subspace of pairwise distances less
than $D$, enumerated bijectively by the natural numbers, whose successor map is
$K$-Lipschitz. Thus the map has no fixed point, and every point lies on one forward orbit.

Source: proved here. -/
theorem exists_closed_contracting_shift (hX : ¬ CompleteSpace X) {K : ℝ≥0} (hK : 0 < K)
    (hK' : K < 1) {D : ℝ} (hD : 0 < D) :
    ∃ s : Set X, IsClosed s ∧ (∀ x ∈ s, ∀ y ∈ s, dist x y < D) ∧
      ∃ e : ℕ ≃ s, LipschitzWith K (fun x ↦ e (e.symm x + 1)) := by
  let emb (x : X) : Completion X := x
  have H : ¬ Surjective emb := fun hs ↦ hX
    (((Completion.isUniformInducing_coe X).completeSpace_congr hs).mpr inferInstance)
  obtain ⟨z,hz⟩ := not_forall.mp H
  obtain ⟨v,hv,hvi,hvt,diam,hstep⟩ := exists_contracting_sequence_to_boundary
    (Completion.denseRange_coe z) hz (show (0:ℝ) < K from hK) (show (K:ℝ) < 1 from hK') hD
  choose u hu using hv
  have hi : Injective u := fun i j e ↦ hvi (by rw [← hu,← hu,e])
  let e := Equiv.ofInjective u hi
  have dc (i j : ℕ) : dist (u i) (u j) = dist (v i) (v j) := by
    rw [← hu i,← hu j,Completion.dist_eq]
  refine ⟨range u,isClosed_range_of_not_tendsto (fun x f hf h ↦ ?_),?_,e,?_⟩
  · have H₁ := hvt.comp hf.tendsto_atTop
    have H₂ := ((Completion.continuous_coe X).tendsto x).comp h
    have eq : (fun n ↦ emb (u (f n))) = v ∘ f := funext (fun n ↦ hu (f n))
    have hh : Tendsto (v ∘ f) atTop (𝓝 (emb x)) := eq ▸ H₂
    exact hz ⟨x,tendsto_nhds_unique hh H₁⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; rw [dc]; exact diam ..
  · rw [lipschitzWith_iff_dist_le_mul]; intro x y
    obtain ⟨i,rfl⟩ := e.surjective x; obtain ⟨j,rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply]; change dist (u (i+1)) (u (j+1)) ≤ K * dist (u i) (u j)
    rw [dc,dc i j]; exact hstep ..

/-- **Completeness is detected by one contraction factor on small countable closed sets.**
Fix $0<K<1$ and $D>0$. A metric space is complete if and only if every $K$-Lipschitz
self-map of every nonempty countable closed subspace whose pairwise distances are less
than $D$ has a fixed point. Neither the factor nor the size bound needs to vary.

Source: proved here. -/
theorem completeSpace_iff_fixedPoint_small_countable_closed {K : ℝ≥0} (hK : 0 < K)
    (hK' : K < 1) {D : ℝ} (hD : 0 < D) : CompleteSpace X ↔
      ∀ s : Set X, s.Nonempty → s.Countable → IsClosed s → (∀ x ∈ s, ∀ y ∈ s, dist x y < D) →
        ∀ f : s → s, LipschitzWith K f → ∃ x, IsFixedPt f x := by
  constructor
  · intro hX s hn _ hc _ f hf
    have : Nonempty s := hn.to_subtype
    have : CompleteSpace s := hc.completeSpace_coe
    have h : ContractingWith K f := ⟨hK',hf⟩
    exact ⟨_,h.fixedPoint_isFixedPt⟩
  · intro H; by_contra hx
    obtain ⟨s,hs,hd,e,he⟩ := exists_closed_contracting_shift hx hK hK' hD
    have hc : s.Countable := Set.countable_coe_iff.mp (Countable.of_equiv ℕ e)
    obtain ⟨x,hx⟩ := H s ⟨_,(e 0).property⟩ hc hs hd _ he
    have hh : e.symm x + 1 = e.symm x := e.injective (hx.trans (e.apply_symm_apply x).symm)
    omega

end Metric
