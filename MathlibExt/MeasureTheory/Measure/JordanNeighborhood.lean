/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Compact Jordan neighbourhoods and exhaustions

Choose the thickness of a neighbourhood to avoid the levels that charge its boundary. Taking
the closure preserves this null-boundary property, yet puts the original compact set in the
interior. The same construction, iterated, gives a nested exhaustion of an open set.
-/

public section

open Set Metric MeasureTheory BoxIntegral
open scoped ENNReal

namespace JordanNeighborhood

/-- **Compact null-boundary neighbourhood inside an open set.**
Let $K\subseteq U$ in a proper metric space, with $K$ compact and $U$ open. Suppose the open
sets are measurable and $\mu$ is an s-finite measure (a countable sum of finite measures).
There is a compact $S\subseteq U$ with $K\subseteq\operatorname{int} S$ and $\mu(\partial S)=0$;
moreover, $S$ is the closure of its interior.

Source: The Euclidean compact Jordan neighbourhood problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Exercise 10.5.6, p. 127, with
Proposition 10.5.1, p. 123. The proper metric space, s-finite measure and closure-of-interior
formulation is derived here. -/
theorem exists_compact_null_frontier {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ S : Set X, IsCompact S ∧ K ⊆ interior S ∧ S ⊆ U ∧ μ (frontier S) = 0 ∧
      closure (interior S) = S := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨r, ⟨hr, hrδ⟩, hn⟩ := exists_null_frontier_thickening μ K hδ
  let V := thickening r K
  have ho : IsOpen V := isOpen_thickening
  have hb : Bornology.IsBounded V := hK.isBounded.thickening
  refine ⟨closure V, hb.isCompact_closure, (self_subset_thickening hr K).trans
    ho.subset_interior_closure, ?_, measure_mono_null frontier_closure_subset hn, ?_⟩
  · exact (closure_thickening_subset_cthickening r K).trans ((cthickening_mono hrδ.le K).trans hsub)
  · exact isClosed_closure.closure_interior_subset.antisymm
      (closure_mono ho.subset_interior_closure)

variable {n : ℕ}
local notation "E" => (Fin n → ℝ)

private theorem indicator_hasIntegral {S : Set E} (hS : IsCompact S) (hn : volume (frontier S) = 0)
    {I : Box (Fin n)} (hI : S ⊆ Box.Icc I) : HasIntegral I IntegrationParams.Riemann
      (S.indicator (fun _ => (1 : ℝ))) BoxAdditiveMap.volume (volume.real S) := by
  have hb : ∃ C : ℝ, ∀ x ∈ Box.Icc I, ‖S.indicator (fun _ => (1 : ℝ)) x‖ ≤ C := by
    refine ⟨1, fun x _ => ?_⟩
    by_cases hx : x ∈ S <;> simp [hx]
  have hc : ∀ᵐ x ∂volume, ContinuousAt (S.indicator (fun _ => (1 : ℝ))) x := by
    filter_upwards [compl_mem_ae_iff.mpr hn] with x hx using
      continuousOn_const.continuousAt_indicator hx
  have hv : (∫ x in I, S.indicator (fun _ => (1 : ℝ)) x) = volume.real S := by
    rw [setIntegral_congr_set I.coe_ae_eq_Icc, integral_indicator hS.measurableSet,
      Measure.restrict_restrict_of_subset hI, setIntegral_const]; simp
  rw [← hv]
  unfold BoxAdditiveMap.volume
  exact AEContinuous.hasBoxIntegral (I := I) (volume : Measure E) hb hc IntegrationParams.Riemann

/-- **A compact Jordan measurable neighbourhood of a given compact set.**
If $K$ is compact and contained in an open set $U\subseteq\mathbb R^n$, there exists a compact
set $S$ inside $U$ containing $K$ in its interior. Its boundary has Lebesgue measure zero. In
any nondegenerate rectangular box whose closure contains $S$, the tagged Riemann integral of the
indicator of $S$ exists and equals its Lebesgue volume. Tags may lie on the cell faces and
weights are cell volumes.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.5, Exercise 10.5.6, p. 127. Proposition 10.5.1, p. 123, states the null-boundary criterion
for Jordan measurability. The tagged-integral characterization with its Lebesgue volume value
is derived here. -/
theorem exists_compact_jordan_neighborhood {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ S : Set E, IsCompact S ∧ K ⊆ interior S ∧ S ⊆ U ∧
    volume (frontier S) = 0 ∧ ∀ I : Box (Fin n), S ⊆ Box.Icc I →
      HasIntegral I IntegrationParams.Riemann (S.indicator (fun _ => (1 : ℝ)))
        BoxAdditiveMap.volume (volume.real S) := by
  obtain ⟨S, hS, hi, hs, hn, -⟩ := exists_compact_null_frontier volume hK hU hKU
  exact ⟨S, hS, hi, hs, hn, fun _ hI => indicator_hasIntegral hS hn hI⟩

/-- **Nested exhaustion of an open Euclidean set by compact Jordan neighbourhoods.**
Every open $U\subseteq\mathbb R^n$ is the union of a sequence of compact sets $S_k\subseteq U$
with null boundary. Each $S_k$ is contained in the interior of $S_{k+1}$, and even the union of
the interiors equals $U$.

Source: The single compact neighbourhood problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Exercise 10.5.6, p. 127,
with the boundary criterion of Proposition 10.5.1, p. 123. The nested exhaustion is derived
here. -/
theorem exists_nested_jordan_exhaustion {U : Set E} (hU : IsOpen U) :
    ∃ S : ℕ → Set E, (∀ k, IsCompact (S k) ∧ volume (frontier (S k)) = 0 ∧ S k ⊆ U) ∧
      (∀ k, S k ⊆ interior (S (k + 1))) ∧ (⋃ k, interior (S k)) = U ∧ (⋃ k, S k) = U := by
  have hs : IsSigmaCompact U := by
    rw [isSigmaCompact_iff_sigmaCompactSpace]
    let := hU.locallyCompactSpace
    infer_instance
  obtain ⟨C, hc, hcov⟩ := hs
  have hsub (k) : C k ⊆ U := hcov ▸ subset_iUnion C k
  let T := {s : Set E // IsCompact s ∧ volume (frontier s) = 0 ∧ s ⊆ U}
  have step (s : T) (k : ℕ) : ∃ t : T, (s.val ∪ C k) ⊆ interior t.val := by
    obtain ⟨t, ht, hi, hu, hz, -⟩ := exists_compact_null_frontier volume (s.2.1.union (hc k)) hU
      (union_subset s.2.2.2 (hsub k))
    exact ⟨⟨t, ht, hz, hu⟩, hi⟩
  let empty : T := ⟨∅, isCompact_empty, by simp, empty_subset _⟩
  let S : ℕ → T := Nat.rec empty fun k s => (step s k).choose
  have hstep (k) : (S k).val ∪ C k ⊆ interior (S (k+1)).val := (step (S k) k).choose_spec
  have hIn : (⋃ k, interior (S k).val) = U := by
    apply Subset.antisymm (iUnion_subset fun k => interior_subset.trans (S k).2.2.2)
    apply hcov.ge.trans
    exact iUnion_subset fun k => (subset_union_right.trans (hstep k)).trans
      (subset_iUnion (fun j => interior (S j).val) (k + 1))
  refine ⟨fun k => (S k).val, fun k => (S k).property, fun k => subset_union_left.trans (hstep k),
    hIn, Subset.antisymm (iUnion_subset fun k => (S k).2.2.2) ?_⟩
  exact hIn.ge.trans (iUnion_mono fun _ => interior_subset)

end JordanNeighborhood
