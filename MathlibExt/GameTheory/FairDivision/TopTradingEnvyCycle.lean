/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.EnvyCycleElimination
import Mathlib.Tactic

/-!
# Top-trading envy-cycle elimination for chores

Agents with monotone costs share indivisible chores. Chores are given out one at a time, each to
an agent who envies nobody, a sink of the envy graph. If there is no sink, the bundles are first
rotated along a cycle of the top-trading envy graph, in which each agent points to an agent it
envies whose bundle is the cheapest for it. Every agent on the cycle then holds a cheapest bundle,
so it is a sink, and the rotation keeps envy-freeness up to one chore (EF1). Bhaskar, Sricharan
and Vaish show that the algorithm ends with an EF1 allocation, where rotating an arbitrary envy
cycle, as for goods, can break EF1.

## Main definitions

* `Envies`, `IsSink`: envy for chores and the sinks of the envy graph.
* `IsEF1`: envy-freeness up to one chore.
* `IsTopTradingEdge`, `TopTradingCycle`, `TopTradingCycle.swapped`: the top-trading envy graph,
  its cycles and the allocation swapped along a cycle.
* `Step`: one step of top-trading envy-cycle elimination.

## Main results

* `topTradingEnvyCycleElimination`: the algorithm stops after finitely many steps whatever the
  choices, only once every chore is assigned, and every final allocation is complete and EF1.

## Implementation notes

Partial allocations are those of `EnvyCycleElimination`, a map from chores to `Option ι`, with
bundles `Indivisible.bundle`. A top-trading cycle is an envy cycle for the negated costs
(`TopTradingCycle.toCycle`), so its swapped allocation reassigns the bundles along the donor
permutation `EnvyCycleElimination.Cycle.donor`. A cycle exists when there is no sink: each agent
points to a cheapest bundle, the walk from any agent closes up, and
`Indivisible.walk_contains_cycle` gives a cycle, applied to the 0–1 matrix of top-trading edges.

The source states EF1 with an item removed from either bundle; for monotone costs this follows
from the form here (`isEF1_either_of_isEF1`), and the main theorem states both.

Public helpers: `TopTradingCycle.toCycle`, `TopTradingCycle.donor`, `bundle_swapped`,
`bundle_swapped_agent`, `bundle_swapped_off`, `isSink_swapped_agent`, `isEF1_swapped`,
`isEF1_give`, `isEF1_empty`, `isEF1_either_of_isEF1` and `exists_topTradingCycle`.

## References

* U. Bhaskar, A. R. Sricharan and R. Vaish, *On approximate envy-freeness for indivisible chores
  and mixed resources*, APPROX/RANDOM 2021, LIPIcs 207, 1:1–1:23.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.TopTradingEnvyCycle

open Indivisible (bundle)
open EnvyCycleElimination (give reassign Cycle bundle_reassign bundle_give_self bundle_give_of_ne
  give_apply reassign_eq_none_iff envy_iff)

variable {ι γ : Type*} [Fintype γ] [DecidableEq ι]

/-- **Envy for chores.** Let agents have costs $c_i$ on the sets of chores, and let $A$ be a
partial allocation with bundles $A_i$. Agent $i$ envies agent $k$ if $c_i(A_k) < c_i(A_i)$.

Source: introduced here, for the envy graph of U. Bhaskar, A. R. Sricharan and R. Vaish, *On
approximate envy-freeness for indivisible chores and mixed resources*, APPROX/RANDOM 2021, LIPIcs
207, 1:1–1:23, Section 3 (the published version, open access, the version read), which is stated
there for valuations $v_i$, here $v_i = -c_i$. -/
def Envies (c : ι → Finset γ → ℝ) (A : γ → Option ι) (i k : ι) : Prop :=
  c i (bundle A (some k)) < c i (bundle A (some i))

/-- **Sink of the envy graph.** Let agents have costs $c_i$ on the sets of chores, and let $A$ be
a partial allocation with bundles $A_i$. Agent $i$ is a sink if it envies nobody:
$c_i(A_i) \le c_i(A_k)$ for every agent $k$.

Source: introduced here, for the sinks of U. Bhaskar, A. R. Sricharan and R. Vaish, *On
approximate envy-freeness for indivisible chores and mixed resources*, APPROX/RANDOM 2021, LIPIcs
207, 1:1–1:23, Section 5.1, Algorithm 2 (the published version, open access, the version read),
which are stated there for valuations $v_i$, here $v_i = -c_i$. -/
def IsSink (c : ι → Finset γ → ℝ) (A : γ → Option ι) (i : ι) : Prop :=
  ∀ k, ¬ Envies c A i k

/-- **Envy-freeness up to one chore.** Let agents have costs $c_i$ on the sets of chores. A
partial allocation $A$ with bundles $A_i$ is EF1 if for all agents $i$ and $k$ with $A_i$
nonempty there is a chore $e \in A_i$ with $c_i(A_i \setminus \{e\}) \le c_i(A_k)$.

Source: introduced here, for the EF1 allocations of U. Bhaskar, A. R. Sricharan and R. Vaish,
*On approximate envy-freeness for indivisible chores and mixed resources*, APPROX/RANDOM 2021,
LIPIcs 207, 1:1–1:23, Section 3 (the published version, open access, the version read), which
are stated there for valuations $v_i$, here $v_i = -c_i$, with an item of either bundle removed. -/
def IsEF1 [DecidableEq γ] (c : ι → Finset γ → ℝ) (A : γ → Option ι) : Prop :=
  ∀ i k, (bundle A (some i)).Nonempty →
    ∃ e ∈ bundle A (some i), c i ((bundle A (some i)).erase e) ≤ c i (bundle A (some k))

/-- **Top-trading envy graph.** Let agents have costs $c_i$ on the sets of chores, and let $A$ be
a partial allocation with bundles $A_i$. There is an edge from agent $i$ to agent $k$ if $i$
envies $k$ and $A_k$ is a cheapest bundle for $i$: $c_i(A_k) < c_i(A_i)$ and
$c_i(A_k) \le c_i(A_j)$ for every agent $j$.

Source: introduced here, for the top-trading envy graph of U. Bhaskar, A. R. Sricharan and
R. Vaish, *On approximate envy-freeness for indivisible chores and mixed resources*, APPROX/RANDOM
2021, LIPIcs 207, 1:1–1:23, Section 3 (the published version, open access, the version read),
which is stated there for valuations $v_i$, here $v_i = -c_i$. -/
def IsTopTradingEdge (c : ι → Finset γ → ℝ) (A : γ → Option ι) (i k : ι) : Prop :=
  Envies c A i k ∧ ∀ j, c i (bundle A (some k)) ≤ c i (bundle A (some j))

/-- **Top-trading envy cycle.** Let agents have costs $c_i$ on the sets of chores, and let $A$ be
a partial allocation. A top-trading envy cycle of length $m \ge 2$ is a sequence of distinct
agents $i_0, \dots, i_{m-1}$ with an edge of the top-trading envy graph from each $i_t$ to
$i_{t+1}$, indices taken mod $m$.

Source: introduced here, for the cycles of the top-trading envy graph of U. Bhaskar,
A. R. Sricharan and R. Vaish, *On approximate envy-freeness for indivisible chores and mixed
resources*, APPROX/RANDOM 2021, LIPIcs 207, 1:1–1:23, Section 3 and Lemma 6 (the published
version, open access, the version read), which are stated there for valuations $v_i$, here
$v_i = -c_i$. -/
structure TopTradingCycle (c : ι → Finset γ → ℝ) (A : γ → Option ι) where
  /-- The length `m` of the cycle. -/
  length : ℕ
  two_le : 2 ≤ length
  /-- The agent `i_t` at position `t`. -/
  agent : ZMod length → ι
  injective : Function.Injective agent
  edge : ∀ t, IsTopTradingEdge c A (agent t) (agent (t + 1))

namespace TopTradingCycle

variable {c : ι → Finset γ → ℝ} {A : γ → Option ι}

-- A top-trading cycle is an envy cycle for the negated costs.
def toCycle (C : TopTradingCycle c A) : Cycle (fun i S => -c i S) A where
  length := C.length
  two_le := C.two_le
  agent := C.agent
  injective := C.injective
  envy_next t := envy_iff.2 (neg_lt_neg (C.edge t).1)

-- The permutation sending each agent of the cycle to the agent it points to, and fixing the
-- others.
noncomputable def donor (C : TopTradingCycle c A) : Equiv.Perm ι :=
  C.toCycle.donor

/-- **The allocation swapped along a top-trading envy cycle.** Let agents have costs $c_i$ on the
sets of chores, let $A$ be a partial allocation with bundles $A_i$, and let $C$ be a top-trading
envy cycle. The swapped allocation $A^C$ gives each agent $i_t$ of $C$ the bundle $A_{i_{t+1}}$
of the agent it points to, and every other agent its own bundle.

Source: introduced here, for the cycle-swapped allocations of U. Bhaskar, A. R. Sricharan and
R. Vaish, *On approximate envy-freeness for indivisible chores and mixed resources*, APPROX/RANDOM
2021, LIPIcs 207, 1:1–1:23, Section 3 (the published version, open access, the version read),
which are stated there for valuations $v_i$, here $v_i = -c_i$. -/
noncomputable def swapped (C : TopTradingCycle c A) : γ → Option ι :=
  reassign A C.donor

-- After the swap, agent `i` holds the old bundle of `C.donor i`.
theorem bundle_swapped (C : TopTradingCycle c A) (i : ι) :
    bundle C.swapped (some i) = bundle A (some (C.donor i)) :=
  bundle_reassign A C.donor i

-- An agent of the cycle receives the bundle of the agent it points to.
theorem bundle_swapped_agent (C : TopTradingCycle c A) (t : ZMod C.length) :
    bundle C.swapped (some (C.agent t)) = bundle A (some (C.agent (t + 1))) := by
  rw [bundle_swapped]
  exact congrArg (fun i => bundle A (some i)) (C.toCycle.donor_agent t)

-- An agent off the cycle keeps its bundle.
theorem bundle_swapped_off (C : TopTradingCycle c A) {i : ι} (hi : i ∉ Set.range C.agent) :
    bundle C.swapped (some i) = bundle A (some i) := by
  rw [bundle_swapped]
  exact congrArg (fun i => bundle A (some i)) (C.toCycle.donor_off hi)

-- After the swap, every agent of the cycle holds a cheapest bundle, so it is a sink.
theorem isSink_swapped_agent (C : TopTradingCycle c A) (t : ZMod C.length) :
    IsSink c C.swapped (C.agent t) := by
  intro k hk
  unfold Envies at hk
  rw [bundle_swapped_agent, bundle_swapped] at hk
  exact absurd ((C.edge t).2 (C.donor k)) (not_le.2 hk)

end TopTradingCycle

section EF1

variable [DecidableEq γ] {c : ι → Finset γ → ℝ}

-- The empty allocation is EF1.
theorem isEF1_empty (c : ι → Finset γ → ℝ) : IsEF1 c (fun _ => none) := by
  intro i _ h
  obtain ⟨g, hg⟩ := h
  simp [Indivisible.bundle] at hg

-- Swapping along a top-trading envy cycle keeps an allocation EF1, for monotone costs.
theorem isEF1_swapped (hm : ∀ i, Monotone (c i)) {A : γ → Option ι} (h : IsEF1 c A)
    (C : TopTradingCycle c A) : IsEF1 c C.swapped := by
  intro i k hi
  by_cases hmem : i ∈ Set.range C.agent
  · obtain ⟨t, rfl⟩ := hmem
    obtain ⟨e, he⟩ := hi
    refine ⟨e, he, ?_⟩
    calc c (C.agent t) ((bundle C.swapped (some (C.agent t))).erase e)
        ≤ c (C.agent t) (bundle C.swapped (some (C.agent t))) :=
          hm _ (Finset.erase_subset _ _)
      _ ≤ c (C.agent t) (bundle C.swapped (some k)) := by
          rw [C.bundle_swapped_agent, C.bundle_swapped]
          exact (C.edge t).2 (C.donor k)
  · rw [C.bundle_swapped_off hmem] at hi ⊢
    rw [C.bundle_swapped k]
    exact h i (C.donor k) hi

-- Giving an unassigned chore to a sink keeps an allocation EF1, for monotone costs.
theorem isEF1_give (hm : ∀ i, Monotone (c i)) {A : γ → Option ι} (h : IsEF1 c A) {g : γ}
    (hg : A g = none) {i : ι} (hi : IsSink c A i) : IsEF1 c (give A g i) := by
  -- Every bundle can only grow.
  have hgrow (k : ι) : bundle A (some k) ⊆ bundle (give A g i) (some k) := by
    by_cases e : i = k
    · subst e
      rw [bundle_give_self A g i hg]
      exact Finset.subset_insert _ _
    · rw [bundle_give_of_ne A g hg e]
  intro j k hj
  by_cases e : i = j
  · subst e
    have hn : g ∉ bundle A (some i) := by simp [Indivisible.bundle, hg]
    refine ⟨g, by rw [bundle_give_self A g i hg]; exact Finset.mem_insert_self _ _, ?_⟩
    rw [bundle_give_self A g i hg, Finset.erase_insert hn]
    exact (not_lt.1 (hi k)).trans (hm i (hgrow k))
  · rw [bundle_give_of_ne A g hg e] at hj ⊢
    obtain ⟨x, hx, hval⟩ := h j k hj
    exact ⟨x, hx, hval.trans (hm j (hgrow k))⟩

-- For monotone costs, EF1 gives the source's form, with a chore of either bundle removed.
theorem isEF1_either_of_isEF1 (hm : ∀ i, Monotone (c i)) {A : γ → Option ι} (h : IsEF1 c A)
    (i k : ι) (hne : (bundle A (some i) ∪ bundle A (some k)).Nonempty) :
    ∃ j ∈ bundle A (some i) ∪ bundle A (some k),
      c i ((bundle A (some i)).erase j) ≤ c i ((bundle A (some k)).erase j) := by
  by_cases hi : (bundle A (some i)).Nonempty
  · obtain ⟨e, he, hval⟩ := h i k hi
    refine ⟨e, Finset.mem_union_left _ he, ?_⟩
    by_cases hik : i = k
    · subst hik
      exact le_rfl
    · have hnot : e ∉ bundle A (some k) := by
        intro hk
        simp only [Indivisible.bundle, Finset.mem_filter, Finset.mem_univ, true_and] at he hk
        rw [he] at hk
        exact hik (Option.some_injective _ hk)
      rwa [Finset.erase_eq_of_notMem hnot]
  · rw [Finset.not_nonempty_iff_eq_empty] at hi
    rw [hi, Finset.empty_union] at hne
    obtain ⟨j, hj⟩ := hne
    refine ⟨j, Finset.mem_union_right _ hj, ?_⟩
    rw [hi, Finset.erase_empty]
    exact hm i (Finset.empty_subset _)

end EF1

-- Without a sink, the top-trading envy graph has a cycle.
theorem exists_topTradingCycle [Finite ι] [Nonempty ι] {c : ι → Finset γ → ℝ}
    {A : γ → Option ι} (hs : ¬ ∃ i, IsSink c A i) : Nonempty (TopTradingCycle c A) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  -- Each agent points to an agent with a cheapest bundle for it.
  have hbest (i : ι) : ∃ k, ∀ j, c i (bundle A (some k)) ≤ c i (bundle A (some j)) := by
    obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ
      (fun k => c i (bundle A (some k))) Finset.univ_nonempty
    exact ⟨k, fun j => hk j (Finset.mem_univ j)⟩
  choose f hf using hbest
  have hedge (i : ι) : IsTopTradingEdge c A i (f i) := by
    refine ⟨?_, hf i⟩
    obtain ⟨k, hk⟩ := not_forall.1 (fun h : ∀ k, ¬ Envies c A i k => hs ⟨i, h⟩)
    exact lt_of_le_of_lt (hf i k) (not_not.1 hk)
  -- The 0–1 matrix of top-trading edges, with each agent holding the item named after it.
  let w : ι → ι → ℝ := fun i k => if IsTopTradingEdge c A i k then 1 else 0
  have hb (i : ι) : Indivisible.bundle (id : ι → ι) i = {i} := by
    ext j
    simp [Indivisible.bundle]
  have hirr (i : ι) : ¬ IsTopTradingEdge c A i i := fun h => lt_irrefl _ h.1
  have he (i k : ι) : Indivisible.Envy w id i k ↔ IsTopTradingEdge c A i k := by
    simp only [Indivisible.Envy, Indivisible.value, hb, Indivisible.bundleValue_singleton, w,
      hirr i, ↓reduceIte]
    split_ifs with h <;> simp [h]
  -- The walk from any agent along `f` repeats an agent.
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] i₀)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  obtain ⟨m, cyc, hm2, hinj, hcyc⟩ := Indivisible.walk_contains_cycle w id (b - a)
    (fun k => f^[a + k] i₀)
    (fun k _ => by
      rw [he, show a + (k + 1) = (a + k) + 1 by omega, Function.iterate_succ_apply']
      exact hedge _)
    (by simp only [Nat.add_sub_cancel' hlt.le, Nat.add_zero]; exact heq.symm)
    (by omega)
  exact ⟨⟨m, hm2, cyc, hinj, fun t => (he _ _).1 (hcyc t)⟩⟩

/-- **Top-trading envy-cycle elimination, one step.** Let agents have costs $c_i$ on the sets of
chores. A state is a list of the chores still to give out and a partial allocation $A$. In one
step, if no agent is a sink of the envy graph, the bundles are swapped along a top-trading envy
cycle $C$, giving $A^C$, with the same list; otherwise the first chore of the list, unassigned in
$A$, is given to a sink, and the list loses that chore.

Source: introduced here, for Algorithm 2 of U. Bhaskar, A. R. Sricharan and R. Vaish, *On
approximate envy-freeness for indivisible chores and mixed resources*, APPROX/RANDOM 2021, LIPIcs
207, 1:1–1:23, Section 5.1 (the published version, open access, the version read), which is
stated there for valuations $v_i$, here $v_i = -c_i$. -/
inductive Step [DecidableEq γ] (c : ι → Finset γ → ℝ) :
    List γ × (γ → Option ι) → List γ × (γ → Option ι) → Prop
  | swap {gs : List γ} {A : γ → Option ι} (hs : ¬ ∃ i, IsSink c A i) (C : TopTradingCycle c A) :
      Step c (gs, A) (gs, C.swapped)
  | assign {g : γ} {gs : List γ} {A : γ → Option ι} {i : ι} (hi : IsSink c A i)
      (hg : A g = none) : Step c (g :: gs, A) (gs, give A g i)

section Algorithm

variable [DecidableEq γ] {c : ι → Finset γ → ℝ}

-- A step keeps the chores still to give out distinct and unassigned, keeps every chore either
-- still to give out or assigned, and, for monotone costs, keeps the allocation EF1.
private theorem Step.invariant (hm : ∀ i, Monotone (c i)) {s t : List γ × (γ → Option ι)}
    (h : Step c s t) :
    (s.1.Nodup ∧ (∀ g ∈ s.1, s.2 g = none) → t.1.Nodup ∧ ∀ g ∈ t.1, t.2 g = none) ∧
      ((∀ g, g ∈ s.1 ∨ ∃ i, s.2 g = some i) → ∀ g, g ∈ t.1 ∨ ∃ i, t.2 g = some i) ∧
      (IsEF1 c s.2 → IsEF1 c t.2) := by
  cases h with
  | @swap gs A hs C =>
    refine ⟨fun ⟨hn, hp⟩ => ⟨hn, fun g hg => ?_⟩, fun hcov g => ?_,
      fun he => isEF1_swapped hm he C⟩
    · exact (reassign_eq_none_iff A C.donor g).2 (hp g hg)
    · rcases hcov g with hg | ⟨i, hi⟩
      · exact Or.inl hg
      · refine Or.inr (Option.ne_none_iff_exists'.1 fun h0 => ?_)
        have h1 := (reassign_eq_none_iff A C.donor g).1 h0
        have hi' : A g = some i := hi
        rw [hi'] at h1
        exact Option.some_ne_none _ h1
  | @assign g gs A i hi hg =>
    refine ⟨fun ⟨hn, hp⟩ => ⟨(List.nodup_cons.1 hn).2, fun x hx => ?_⟩, fun hcov x => ?_,
      fun he => isEF1_give hm he hg hi⟩
    · have hne : x ≠ g := fun e => (List.nodup_cons.1 hn).1 (e ▸ hx)
      change give A g i x = none
      rw [give_apply]
      simp only [hne, ↓reduceIte]
      exact hp x (List.mem_cons_of_mem _ hx)
    · change x ∈ gs ∨ ∃ j, give A g i x = some j
      by_cases e : x = g
      · exact Or.inr ⟨i, by rw [give_apply]; simp only [e, ↓reduceIte]⟩
      · rw [give_apply]
        simp only [e, ↓reduceIte]
        rcases hcov x with hx | hx
        · exact Or.inl ((List.mem_cons.1 hx).resolve_left e)
        · exact Or.inr hx

omit [DecidableEq γ] in
-- Twice the number of chores still to give out, plus one if there is no sink.
private noncomputable def measure (c : ι → Finset γ → ℝ) (s : List γ × (γ → Option ι)) : ℕ := by
  classical exact 2 * s.1.length + if ∃ i, IsSink c s.2 i then 0 else 1

omit [DecidableEq γ] in
private theorem measure_of_sink {s : List γ × (γ → Option ι)} (h : ∃ i, IsSink c s.2 i) :
    measure c s = 2 * s.1.length := by
  classical
  simp [measure, h]

omit [DecidableEq γ] in
private theorem measure_of_not_sink {s : List γ × (γ → Option ι)} (h : ¬ ∃ i, IsSink c s.2 i) :
    measure c s = 2 * s.1.length + 1 := by
  classical
  simp [measure, h]

omit [DecidableEq γ] in
private theorem measure_le (s : List γ × (γ → Option ι)) : measure c s ≤ 2 * s.1.length + 1 := by
  by_cases h : ∃ i, IsSink c s.2 i
  · rw [measure_of_sink h]
    omega
  · rw [measure_of_not_sink h]

-- Every step decreases the measure.
private theorem Step.measure_lt {s t : List γ × (γ → Option ι)} (h : Step c s t) :
    measure c t < measure c s := by
  cases h with
  | @swap gs A hs C =>
    rw [measure_of_sink (s := (gs, C.swapped)) ⟨_, C.isSink_swapped_agent 0⟩,
      measure_of_not_sink (s := (gs, A)) hs]
    dsimp only
    omega
  | @assign g gs A i hi hg =>
    have h1 := measure_le (c := c) (gs, give A g i)
    rw [measure_of_sink (s := (g :: gs, A)) ⟨i, hi⟩]
    dsimp only at h1 ⊢
    simp only [List.length_cons] at h1 ⊢
    omega

-- The algorithm cannot run forever.
private theorem step_wellFounded (c : ι → Finset γ → ℝ) :
    WellFounded (fun next current => Step c current next) :=
  Subrelation.wf (fun {_ _} h => Step.measure_lt h) (InvImage.wf (measure c) wellFounded_lt)

-- With chores still to give out, the first one unassigned, a step is possible.
private theorem exists_step [Finite ι] [Nonempty ι] (c : ι → Finset γ → ℝ) (g : γ)
    (gs : List γ) (A : γ → Option ι) (hg : A g = none) : ∃ t, Step c (g :: gs, A) t := by
  by_cases hs : ∃ i, IsSink c A i
  · obtain ⟨i, hi⟩ := hs
    exact ⟨_, .assign hi hg⟩
  · obtain ⟨C⟩ := exists_topTradingCycle hs
    exact ⟨_, .swap hs C⟩

/-- **Top-trading envy-cycle elimination gives EF1 for monotone chores.** Let finitely many
agents, at least one, have monotone costs $c_i$ on the sets of finitely many chores, and list the
chores once each. Start with no chore assigned and repeat the steps of top-trading envy-cycle
elimination: if no agent is a sink of the envy graph, swap the bundles along a top-trading envy
cycle; otherwise give the next chore of the list to a sink. Then:

1. every sequence of steps is finite, whatever cycles and sinks are chosen;
2. every allocation reached is EF1, and a state from which no step is possible has given out every
   chore;
3. some sequence of steps gives out every chore;
4. every allocation $A$ reached with every chore given out assigns every chore and is EF1: for all
   agents $i$ and $k$ with $A_i$ nonempty there is $e \in A_i$ with
   $c_i(A_i \setminus \{e\}) \le c_i(A_k)$; and for all $i$ and $k$ with $A_i \cup A_k$ nonempty
   there is a chore $j \in A_i \cup A_k$ with
   $c_i(A_i \setminus \{j\}) \le c_i(A_k \setminus \{j\})$.

Source's version: the source has valuations $v_i = -c_i$, monotone non-increasing, and states
EF1 in the second form of item 4.

Source: U. Bhaskar, A. R. Sricharan and R. Vaish, *On approximate envy-freeness for indivisible
chores and mixed resources*, APPROX/RANDOM 2021, LIPIcs 207, 1:1–1:23, Section 5.1, Algorithm 2
and Theorem 3, with Lemmas 6–10 of Section 5.2 and their proofs (the published version, open
access, the version read). -/
theorem topTradingEnvyCycleElimination [Finite ι] [Nonempty ι] (c : ι → Finset γ → ℝ)
    (hm : ∀ i, Monotone (c i)) (chores : List γ) (hn : chores.Nodup) (ha : ∀ g, g ∈ chores) :
    WellFounded (fun next current => Step c current next) ∧
      (∀ s, Relation.ReflTransGen (Step c) (chores, fun _ => none) s →
        IsEF1 c s.2 ∧ ((∀ t, ¬ Step c s t) → s.1 = [])) ∧
      (∃ A, Relation.ReflTransGen (Step c) (chores, fun _ => none) ([], A)) ∧
      ∀ A, Relation.ReflTransGen (Step c) (chores, fun _ => none) ([], A) →
        (∀ g, ∃ i, A g = some i) ∧ IsEF1 c A ∧
        ∀ i k, (bundle A (some i) ∪ bundle A (some k)).Nonempty →
          ∃ j ∈ bundle A (some i) ∪ bundle A (some k),
            c i ((bundle A (some i)).erase j) ≤ c i ((bundle A (some k)).erase j) := by
  -- The invariants along every sequence of steps from the start.
  have hinv : ∀ s, Relation.ReflTransGen (Step c) (chores, fun _ => none) s →
      (s.1.Nodup ∧ ∀ g ∈ s.1, s.2 g = none) ∧ (∀ g, g ∈ s.1 ∨ ∃ i, s.2 g = some i) ∧
        IsEF1 c s.2 := by
    intro s hs
    induction hs with
    | refl => exact ⟨⟨hn, fun _ _ => rfl⟩, fun g => Or.inl (ha g), isEF1_empty c⟩
    | tail _ step ih =>
      obtain ⟨h1, h2, h3⟩ := step.invariant hm
      exact ⟨h1 ih.1, h2 ih.2.1, h3 ih.2.2⟩
  have hstuck : ∀ s, Relation.ReflTransGen (Step c) (chores, fun _ => none) s →
      (∀ t, ¬ Step c s t) → s.1 = [] := by
    intro s hs hmax
    obtain ⟨rest, A⟩ := s
    cases rest with
    | nil => rfl
    | cons g gs =>
      obtain ⟨t, ht⟩ := exists_step c g gs A ((hinv _ hs).1.2 g List.mem_cons_self)
      exact (hmax t ht).elim
  refine ⟨step_wellFounded c, fun s hs => ⟨(hinv s hs).2.2, hstuck s hs⟩, ?_, ?_⟩
  · -- A state reachable from the start from which no step is possible.
    obtain ⟨s, hs, hmin⟩ := (step_wellFounded c).has_min
      {s | Relation.ReflTransGen (Step c) (chores, fun _ => none) s}
      ⟨_, Relation.ReflTransGen.refl⟩
    have hdone := hstuck s hs fun t ht => hmin t (hs.tail ht) ht
    obtain ⟨rest, A⟩ := s
    change rest = [] at hdone
    subst hdone
    exact ⟨A, hs⟩
  · intro A hA
    obtain ⟨-, hcov, hef⟩ := hinv _ hA
    refine ⟨fun g => (hcov g).resolve_left (List.not_mem_nil), hef, ?_⟩
    exact isEF1_either_of_isEF1 hm hef

end Algorithm

end MathlibExt.GameTheory.FairDivision.TopTradingEnvyCycle
