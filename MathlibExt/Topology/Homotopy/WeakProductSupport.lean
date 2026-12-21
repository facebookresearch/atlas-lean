/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Tactic

/-! # Compact supports in a weak product of pointed spaces -/
noncomputable section
open Set Filter Function Topology
open scoped RestrictedProduct

namespace WeakProduct
variable {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)] (b : ∀ i, X i)
local notation "W" => RestrictedProduct X (fun i ↦ {b i}) cofinite

private def used (K : Set W) := {i | ∃ x ∈ K, x i ≠ b i}

/-- **Compact sets use only finitely many coordinates in the weak product.**
For a family of pointed $T_1$ spaces with any index set, give the finite-support tuples
the final topology of their finite subproducts. All points of a compact set differ from
the base tuple within one common finite set of coordinates.

Source: Derived here for the finite-subproduct colimit argument in J. P. May, *A Concise Course in
Algebraic Topology*, University of Chicago Press (1999); page numbers of the author's undated
revised online edition, Ch. 22, §1, p. 177
([PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)). -/
public theorem compact_support [∀ i, T1Space (X i)] (K : Set W) (hK : IsCompact K) :
    {i | ∃ x ∈ K, x i ≠ b i}.Finite := by
  classical
  change (used X b K).Finite
  by_contra hi
  -- Infinitely many active indices would give points carrying distinct witness coordinates.
  let e := (show (used X b K).Infinite from hi).natEmbedding
  choose x mem ne using fun n ↦ (e n).property
  have closed (Z : Set W) (hZ : Z ⊆ range x) : IsClosed Z := by
    change IsClosed[RestrictedProduct.topologicalSpace X (fun i ↦ {b i}) cofinite] Z
    simp_rw +instances [RestrictedProduct.topologicalSpace_eq_iSup cofinite, isClosed_iSup_iff,
      isClosed_coinduced]
    intro S hS
    let inc := RestrictedProduct.inclusion X (fun i ↦ {b i}) hS
    have inj : Injective inc := (RestrictedProduct.isEmbedding_inclusion_principal hS).injective
    have small : Sᶜ.Finite := mem_cofinite.mp (le_principal_iff.mp hS)
    -- Only finitely many witnesses can occur on the fixed principal stage.
    let j : ℕ → ι := fun n ↦ (e n).val
    have hj : Injective j := Subtype.val_injective.comp e.injective
    have few : (j ⁻¹' Sᶜ).Finite := small.preimage hj.injOn
    apply Set.Finite.isClosed
    apply ((few.image x).preimage inj.injOn).subset
    intro y hy; obtain ⟨n, hn⟩ := hZ hy
    refine ⟨n, ?_, hn⟩; intro h
    have key : y (j n) = b (j n) := (Filter.eventually_principal.mp y.2) _ h
    exact ne n ((congrArg (fun z : W ↦ z (j n)) hn).trans key)
  have comp := hK.of_isClosed_subset (closed _ Subset.rfl) (range_subset_iff.mpr mem)
  have fin := comp.finite (isDiscrete_iff_forall_mem_exists_isClosed.mpr fun Z hZ ↦
    ⟨Z, closed Z hZ, inter_eq_left.mpr hZ⟩)
  have each (v : W) : {i | v i ≠ b i}.Finite := eventually_cofinite.mp v.2
  have union := fin.biUnion (fun v _ ↦ each v)
  have incl : range (fun n ↦ (e n).val) ⊆ ⋃ v ∈ range x, {i | v i ≠ b i} := by
    rintro _ ⟨n, rfl⟩; exact mem_iUnion₂.mpr ⟨x n, mem_range_self n, ne n⟩
  exact (infinite_range_of_injective (Subtype.val_injective.comp e.injective)) (union.subset incl)

/-- **Continuity into a fixed finite subproduct.**
A family of finite-support tuples supported in one fixed finite set of coordinates is
continuous into the finite-subproduct final topology exactly when each coordinate is continuous.

Source: Derived here for the finite-subproduct colimit argument in J. P. May, *A Concise Course in
Algebraic Topology*, University of Chicago Press (1999); page numbers of the author's undated
revised online edition, Ch. 22, §1, p. 177
([PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)). -/
public theorem continuous_bounded {P : Type*} [TopologicalSpace P] (f : P → W) (s : Finset ι)
    (bound : ∀ p i, i ∉ s → f p i = b i) : Continuous f ↔ ∀ i, Continuous (fun p ↦ f p i) := by
  classical
  constructor
  · intro h i; exact (RestrictedProduct.continuous_eval i).comp h
  · intro h
    let S : Set ι := (s : Set ι)ᶜ
    have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr s.finite_toSet.compl_mem_cofinite
    let g (p : P) : RestrictedProduct X (fun i ↦ {b i}) (𝓟 S) :=
      ⟨(f p : ∀ i, X i), eventually_principal.mpr (fun i hi ↦ bound p i hi)⟩
    have hg : Continuous g := RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr h
    exact (RestrictedProduct.continuous_inclusion hS).comp hg

end WeakProduct
end
