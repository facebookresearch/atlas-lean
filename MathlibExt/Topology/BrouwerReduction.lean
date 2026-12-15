/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Bases

/-!
# Brouwer's reduction theorem

In a second countable space, a nonempty family of closed sets that contains the intersection of
each of its decreasing sequences has a minimal member: Problem 16.11 of O. Ya. Viro, O. A. Ivanov,
N. Yu. Netsvetaev and V. M. Kharlamov, *Elementary Topology Problem Textbook*.

The proof enumerates a countable base `b 0, b 1, …` and builds a decreasing sequence in the family
that, at step `n`, passes to a member missing `b n` whenever there is one inside the current
member. The intersection of the sequence is minimal: a proper closed subset in the family would
miss some basic open set `b n` that meets the intersection, and step `n` would have removed it.

## Main results

* `TopologicalSpace.exists_minimal_of_forall_antitone_iInter_mem`: Brouwer's reduction theorem.
-/

@[expose] public section

open Set

namespace TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- **Brouwer's reduction theorem.** Let $X$ be a second countable topological space and let
$\mathcal{F}$ be a nonempty family of closed subsets of $X$ such that, for every decreasing
sequence $K_1 \supseteq K_2 \supseteq \cdots$ of members of $\mathcal{F}$, the intersection
$\bigcap_{n} K_n$ also belongs to $\mathcal{F}$. Then there is a member $A \in \mathcal{F}$ such
that every $B \in \mathcal{F}$ with $B \subseteq A$ satisfies $B=A$.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
*Elementary Topology Problem Textbook*, §16, Problem 16.11, p. 88.
The Lean statement makes the nonemptiness of the family explicit. -/
theorem exists_minimal_of_forall_antitone_iInter_mem [SecondCountableTopology X]
    {𝓕 : Set (Set X)} (hne : 𝓕.Nonempty) (hclosed : ∀ K ∈ 𝓕, IsClosed K)
    (hdec : ∀ K : ℕ → Set X, Antitone K → (∀ n, K n ∈ 𝓕) → ⋂ n, K n ∈ 𝓕) :
    ∃ A ∈ 𝓕, ∀ B ∈ 𝓕, B ⊆ A → B = A := by
  classical
  obtain ⟨K₀, hK₀⟩ := hne
  -- Enumerate a countable base, with `∅` added so that the enumerated set is nonempty.
  obtain ⟨b, hb⟩ := ((countable_countableBasis X).insert ∅).exists_eq_range (insert_nonempty _ _)
  -- One step: pass to a member of the family inside `K` that misses `b n`, if there is one.
  let step : ℕ → 𝓕 → 𝓕 := fun n K =>
    if h : ∃ L ∈ 𝓕, L ⊆ K.1 ∧ L ∩ b n = ∅ then ⟨h.choose, h.choose_spec.1⟩ else K
  have step_subset : ∀ n K, (step n K).1 ⊆ K.1 := by
    intro n K
    simp only [step]
    split_ifs with h
    · exact h.choose_spec.2.1
    · exact subset_rfl
  have step_inter : ∀ n K, (∃ L ∈ 𝓕, L ⊆ K.1 ∧ L ∩ b n = ∅) → (step n K).1 ∩ b n = ∅ := by
    intro n K h
    simp only [step, h, ↓reduceDIte]
    exact h.choose_spec.2.2
  let K : ℕ → 𝓕 := fun n => Nat.rec (motive := fun _ => 𝓕) ⟨K₀, hK₀⟩ step n
  have K_succ : ∀ n, K (n + 1) = step n (K n) := fun _ => rfl
  have K_anti : Antitone fun n => (K n).1 :=
    antitone_nat_of_succ_le fun n => by rw [K_succ]; exact step_subset n (K n)
  refine ⟨⋂ n, (K n).1, hdec _ K_anti fun n => (K n).2, fun B hB hBA => ?_⟩
  refine hBA.antisymm fun x hx => ?_
  by_contra hxB
  obtain ⟨v, hv, hxv, hvB⟩ :=
    (isBasis_countableBasis X).exists_subset_of_mem_open hxB (hclosed B hB).isOpen_compl
  obtain ⟨n, rfl⟩ : v ∈ range b := hb ▸ mem_insert_of_mem _ hv
  have hstep : ∃ L ∈ 𝓕, L ⊆ (K n).1 ∧ L ∩ b n = ∅ :=
    ⟨B, hB, hBA.trans (iInter_subset _ n), subset_compl_iff_disjoint_left.1 hvB |>.inter_eq⟩
  have hx' : x ∈ (K (n + 1)).1 := mem_iInter.1 hx (n + 1)
  rw [K_succ] at hx'
  exact (step_inter n (K n) hstep).subset ⟨hx', hxv⟩

end TopologicalSpace
