/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.WithTopology
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-! # Isolating a subset of a metrizable space -/

public noncomputable section

open Set Filter Function Topology TopologicalSpace Metric

namespace MichaelModification

variable {X : Type*} [TopologicalSpace X]

/-- **Michael modification along a subset.**

Declare each point of $A$ isolated and retain the original neighborhood basis at every
point outside $A$. Equivalently a set $U$ is open if each $x\in U\setminus A$ has an
original neighborhood contained in $U$.

Source: A. W. Miller, [*On squares of spaces and $F_\sigma$-sets*](https://arxiv.org/pdf/math/0404421v1),
p. 3, the definition immediately before Proposition 3. -/
@[expose, instance_reducible]
def topology (A : Set X) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, x ∉ A → U ∈ 𝓝 x
  isOpen_univ := fun _ _ _ ↦ univ_mem
  isOpen_inter _ _ hU hV x h n := inter_mem (hU x h.1 n) (hV x h.2 n)
  isOpen_sUnion s hs x hx n := by
    obtain ⟨U, hU, hm⟩ := hx; exact mem_of_superset (hs U hU x hm n) (subset_sUnion_of_mem hU)

local notation "M(" A ")" => WithTopology _ (topology A)
local notation "up(" A ")" => WithTopology.toTopology (topology A)
local notation "down(" A ")" => (WithTopology.ofTopology : M(A) → _)

/-- **Neighborhoods and the continuous forgetful map of a Michael modification.**

The identity from the modified space to the original is continuous. At an isolated label
$a\in A$ its singleton is open; at $b\notin A$ a set is a modified neighborhood exactly when
its preimage on the original underlying set is an original neighborhood of $b$.

Source: A. W. Miller, [*On squares of spaces and $F_\sigma$-sets*](https://arxiv.org/pdf/math/0404421v1),
p. 3, the Michael modification before Proposition 3. -/
theorem neighborhoods (A : Set X) : Continuous down(A) ∧
    (∀ a ∈ A, IsOpen ({up(A) a} : Set M(A))) ∧
    ∀ b ∉ A, ∀ U : Set M(A), U ∈ 𝓝 (up(A) b) ↔ up(A) ⁻¹' U ∈ 𝓝 b := by
  have c : Continuous down(A) := ⟨fun _ op x hx _ ↦ op.mem_nhds hx⟩
  refine ⟨c, fun a ha x hx n ↦ ?_, fun b nb U ↦ ⟨?_, ?_⟩⟩
  · exact (n (((WithTopology.toTopology_injective _) hx).symm ▸ ha)).elim
  · intro h; obtain ⟨V, sub, op, hb⟩ := mem_nhds_iff.mp h
    exact mem_of_superset (op b hb nb) (preimage_mono sub)
  · intro h; exact c.continuousAt (x := up(A) b) h

private lemma relative_closure (A : Set X) (s : Set M(A)) {x : M(A)} (nx : x.ofTopology ∉ A)
    (h : x.ofTopology ∈ closure (up(A) ⁻¹' s)) : x ∈ closure s := by
  apply mem_closure_iff_nhds.mpr; intro U hu
  obtain ⟨z, hz, hm⟩ := mem_closure_iff_nhds.mp h _ (((neighborhoods A).2.2 _ nx U).mp hu)
  exact ⟨up(A) z, hz, hm⟩

/-- **Michael modifications of metrizable spaces are hereditarily normal.**

For any subset of a metrizable space, isolating that subset gives a completely normal
space: any two sets that miss each other's closures admit disjoint open neighborhoods.
In particular every subspace of the modification is normal. No countability condition on
the isolated labels is required.

Source: Hereditary normality derived here for the modification described in A. W. Miller,
[*On squares of spaces and $F_\sigma$-sets*](https://arxiv.org/pdf/math/0404421v1), p. 3,
before Proposition 3. -/
theorem hereditarily_normal [MetrizableSpace X] (A : Set X) : CompletelyNormalSpace M(A) := by
  let := TopologicalSpace.metrizableSpaceMetric X
  constructor; intro s t d₁ d₂; apply separatedNhds_iff_disjoint.mp
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, disjoint_bot_left⟩
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, disjoint_bot_right⟩
  let s' := up(A) ⁻¹' s; let t' := up(A) ⁻¹' t
  let faster (a b : Set M(A)) := {x : M(A) | infDist x.ofTopology (up(A) ⁻¹' a) <
    infDist x.ofTopology (up(A) ⁻¹' b)} ∪ (a ∩ down(A) ⁻¹' A)
  have op (a b : Set M(A)) : IsOpen (faster a b) := by
    apply IsOpen.union ((isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)).preimage
      (neighborhoods A).1); exact fun x h n ↦ (n h.2).elim
  have incl (a b : Set M(A)) (d : Disjoint a (closure b)) (hb : b.Nonempty) : a ⊆ faster a b := by
    intro x hx; by_cases ha : x.ofTopology ∈ A; · exact Or.inr ⟨hx, ha⟩
    left; change infDist x.ofTopology _ < infDist x.ofTopology _
    rw [infDist_zero_of_mem (show x.ofTopology ∈ up(A) ⁻¹' a from hx)]
    apply (infDist_pos_iff_notMem_closure (hb.preimage (WithTopology.toTopology_surjective _))).mp
    exact fun h ↦ disjoint_left.mp d hx (relative_closure A b ha h)
  refine ⟨faster s t, faster t s, op s t, op t s, incl s t d₂ ht, incl t s d₁.symm hs, ?_⟩
  apply disjoint_left.mpr; intro x hx hy; rcases hx with h | ⟨h, _⟩ <;> rcases hy with g | ⟨g, _⟩
  · change infDist x.ofTopology s' < infDist x.ofTopology t' at h
    exact h.not_ge (le_of_lt (show infDist x.ofTopology t' < infDist x.ofTopology s' from g))
  · change infDist x.ofTopology s' < infDist x.ofTopology t' at h
    rw [infDist_zero_of_mem (show x.ofTopology ∈ t' from g)] at h; exact h.not_ge infDist_nonneg
  · change infDist x.ofTopology t' < infDist x.ofTopology s' at g
    rw [infDist_zero_of_mem (show x.ofTopology ∈ s' from h)] at g; exact g.not_ge infDist_nonneg
  · exact disjoint_left.mp d₂ h (subset_closure g)

end MichaelModification
