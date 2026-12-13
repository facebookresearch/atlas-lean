/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.IntervalCompactness.CompactOpen
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic

/-!
# Noncompactness of the two spaces of interval self-maps
-/

public noncomputable section
open Set Topology Function Filter
open scoped unitInterval
namespace ContinuousMap.IntervalCompactness

/-- **For a Tychonoff domain, compactness of the interval mapping space means discreteness.**
Let $X$ be completely regular and Hausdorff. Under either the pointwise or the compact-open
topology, the space of continuous maps from $X$ to the unit interval is compact precisely when
$X$ is discrete. The domain need not be finite.

Source: Derived here for the mapping-space compactness question posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.11x, printed p. 136. -/
theorem tychonoff (X : Type*) [TopologicalSpace X] [T35Space X] :
    (CompactSpace {g : X → I // Continuous g} ↔ DiscreteTopology X) ∧
    (CompactSpace C(X, I) ↔ DiscreteTopology X) := by
  have e (x : X) : stoneCechUnit ⁻¹' {stoneCechUnit x} = {x} := by
    ext y; exact injective_stoneCechUnit_of_t35Space.eq_iff
  simpa only [e, discreteTopology_iff_isOpen_singleton] using both_compact_iff X

private lemma interval_connected : PreconnectedSpace I :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc

/-- **Neither the pointwise nor the compact-open space of interval self-maps is compact.**
The space of continuous self-maps of the closed unit interval is noncompact in the topology
of pointwise convergence and also in the compact-open topology.

Source: Noncompactness in the pointwise topology is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.11x, printed p. 136. The same problem asks whether the compact-open space is
compact; the negative answer is given here. -/
theorem interval_noncompact :
    ¬ CompactSpace {g : I → I // Continuous g} ∧ ¬ CompactSpace C(I, I) := by
  have hn : ¬ DiscreteTopology I := by
    intro _; have := interval_connected
    have : Subsingleton I := subsingleton_of_preconnected_totallyDisconnected
    exact zero_ne_one (Subsingleton.elim (0 : I) 1)
  exact ⟨mt (tychonoff I).1.mp hn,mt (tychonoff I).2.mp hn⟩

-- An explicit limit in the ambient cube, not in either mapping space.
def powerMap (n : ℕ) : C(I, I) := ⟨fun t => t^n,continuous_id.pow n⟩
def spike (t : I) : I := if t = 1 then 1 else 0

lemma powers_tendsto : Tendsto (fun n => (powerMap n : I → I)) atTop (𝓝 spike) := by
  apply tendsto_pi_nhds.mpr; intro t; by_cases h : t = 1
  · subst t; simp [powerMap,spike]
  · apply tendsto_subtype_rng.mpr
    have hlt : t.val < 1 := lt_of_le_of_ne t.property.2 (fun he => h (Subtype.ext he))
    simpa [powerMap,spike,h] using tendsto_pow_atTop_nhds_zero_of_lt_one t.property.1 hlt

lemma spike_discontinuous : ¬ Continuous spike := by
  intro h; have := interval_connected
  have pre : spike ⁻¹' Ioi (0 : I) = {1} := by ext t; by_cases ht : t = 1 <;> simp [spike,ht]
  have hopen : IsOpen ({1} : Set I) := pre ▸ isOpen_Ioi.preimage h
  have hall := (show IsClopen ({1} : Set I) from ⟨isClosed_singleton,hopen⟩).eq_univ
    (singleton_nonempty _)
  exact zero_ne_one (show (0 : I) ∈ ({1} : Set I) from hall ▸ mem_univ _)

lemma no_pointwise_subsequence (u : ℕ → ℕ) (hu : StrictMono u) (g : C(I, I)) :
    ¬ Tendsto (fun n => (powerMap (u n) : I → I)) atTop (𝓝 (g : I → I)) := by
  intro h; have e := tendsto_nhds_unique (powers_tendsto.comp hu.tendsto_atTop) h
  exact spike_discontinuous (e ▸ g.continuous)

end ContinuousMap.IntervalCompactness
