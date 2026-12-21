/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.DiscreteTarget.Compact
public import MathlibExt.Topology.ContinuousMap.DiscreteTarget.Pointwise
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Discrete compact-open colorings need not have isolated pointwise colorings
-/

public noncomputable section
open Set Function Topology TopologicalSpace Filter
namespace ContinuousMap.DiscreteTarget

local notation "Cantor" => (ℕ → Bool)
local notation "PMap" X:arg D:arg => {f : X → D // Continuous f}

variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]

lemma compact_discrete [Nontrivial D] :
    DiscreteTopology C(X, D) ↔ ∃ K : Set X, IsCompact K ∧ Hits K := by
  rw [discreteTopology_iff_isOpen_singleton]; constructor
  · intro h; let f := ContinuousMap.const X (Classical.arbitrary D)
    exact (compact_isolated f).mp (h f)
  · exact fun h f => (compact_isolated f).mpr h

lemma point_discrete [Nontrivial D] :
    DiscreteTopology (PMap X D) ↔ Finite (ConnectedComponents X) := by
  rw [discreteTopology_iff_isOpen_singleton]; constructor
  · intro h; let p := point (ContinuousMap.const X (Classical.arbitrary D))
    exact (point_isolated p).2.mp (h p)
  · exact fun h p => (point_isolated p).2.mpr h


lemma infinitely_many_components {A : Type*} [TopologicalSpace A] [TotallyDisconnectedSpace A]
    [Infinite A] : Infinite (ConnectedComponents A) := by
  apply Infinite.of_injective (ConnectedComponents.mk : A → ConnectedComponents A)
  intro x y e; simpa [connectedComponent_eq_singleton] using ConnectedComponents.coe_eq_coe'.mp e

omit [DiscreteTopology D] in
lemma no_chart [DiscreteTopology C(X, D)] (p : PMap X D) (h : ¬ IsOpen ({p} : Set (PMap X D))) :
    IsEmpty (C(X, D) ≃ₜ PMap X D) := ⟨fun e => by
      have o := (isOpen_discrete {e.symm p}).preimage e.symm.continuous
      apply h; convert o using 1; ext q; exact e.symm.injective.eq_iff.symm⟩

/-- **Cantor-space colorings are discrete compact-open but have no isolated point pointwise.**
For the binary sequence space and any nontrivial discrete target, the compact-open mapping
space is discrete. In the topology of pointwise convergence no coloring is isolated. The
two spaces are not homeomorphic, even without fixing the underlying functions.

Source: Derived in connection with the counting problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §25x, Problem 25.6x, printed p. 135.
-/
theorem cantor_contrast (D : Type*) [TopologicalSpace D] [DiscreteTopology D] [Nontrivial D] :
    DiscreteTopology C(Cantor, D) ∧ (∀ p : PMap Cantor D, ¬ IsOpen ({p} : Set (PMap Cantor D))) ∧
      IsEmpty (C(Cantor, D) ≃ₜ PMap Cantor D) := by
  have := ContinuousMap.discreteTopology_of_compact_domain (X := Cantor) (Y := D)
  have inf := infinitely_many_components (A := Cantor)
  have n (p : PMap Cantor D) : ¬ IsOpen ({p} : Set (PMap Cantor D)) :=
    fun h => (not_finite_iff_infinite.mpr inf) ((point_isolated p).2.mp h)
  let p := point (ContinuousMap.const Cantor (Classical.arbitrary D))
  exact ⟨inferInstance,n,no_chart p (n p)⟩

lemma spine_hits (B L : Type*) [TopologicalSpace B] [TopologicalSpace L] [PreconnectedSpace L]
    (l : L) : Hits (range (fun b : B => (b,l))) := by
  intro U cl ⟨⟨b,y⟩,hy⟩
  have vertical := cl.preimage (continuous_const (y := b) |>.prodMk (continuous_id (X := L)))
  have all : (fun t : L => (b,t)) ⁻¹' U = univ := vertical.eq_univ ⟨y,hy⟩
  exact ⟨(b,l),⟨b,rfl⟩,show l ∈ (fun t : L => (b,t)) ⁻¹' U by rw [all]; trivial⟩

/-- **Compact-open colorings can be discrete without a compact dense set in the source.**
On the product of the binary sequence space and the usual real line, the compact slice at
height zero meets every nonempty clopen subset. For any nontrivial discrete target, the
compact-open mapping space is discrete, although no compact subset is dense in the source.

Source: Derived in connection with the counting problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §25x, Problem 25.6x, printed p. 135.
-/
theorem cylinder_contrast (D : Type*) [TopologicalSpace D] [DiscreteTopology D] [Nontrivial D] :
    DiscreteTopology C(Cantor × ℝ, D) ∧ ¬ ∃ K : Set (Cantor × ℝ), IsCompact K ∧ Dense K := by
  constructor
  · apply compact_discrete.mpr; exact ⟨_,isCompact_range (continuous_id.prodMk continuous_const),
      spine_hits Cantor ℝ 0⟩
  · rintro ⟨K,ck,dk⟩; have e := ck.isClosed.closure_eq.symm.trans dk.closure_eq
    exact ck.ne_univ e

end ContinuousMap.DiscreteTarget
