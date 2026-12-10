/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
import MathlibExt.GameTheory.FairDivision.Indivisible
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice.Nat

/-!
# The envy graph and most envious agents of a partial allocation, and envy-cycle rotation

For monotone valuations `v` and a partial allocation `X` (pairwise disjoint bundles, some goods
possibly unallocated), this file defines the envy graph of `X`, the smallest size of an envied
subset of a set of goods, the most envious agents of a set and the champions of an unallocated
good, and proves that rotating the bundles along a directed cycle of the envy graph preserves EFX
and weakly improves every agent, so that repeated rotation reaches an EFX allocation whose envy
graph is acyclic.

## Main definitions

* `envyGraph v X`: the envy graph, a `Digraph` on the agents.
* `minEnviedCard v X S`: the smallest size of a subset of `S` that some agent envies.
* `IsMostEnviousAgent v X S i`: agent `i` is a most envious agent of `S`.
* `Champions v X j i g`: agent `j` champions the unallocated good `g` with respect to agent `i`.
* `rotate X c` and `IsRotationStep v X Y`: rotation of the bundles along a list of agents, and one
  rotation along a directed cycle of the envy graph.

## Main results

* `rotate_spec`: rotating an EFX allocation along a directed cycle of its envy graph gives an EFX
  allocation in which every agent is weakly better off, every agent on the cycle strictly, with
  the same multiset of bundles and the same pool.
* `exists_cycle_of_not_isAcyclic`: an envy graph that is not acyclic has a directed cycle.
* `exists_reflTransGen_isRotationStep`: from an EFX allocation, repeated rotation reaches an EFX
  allocation whose envy graph is acyclic, without decreasing any agent's value.

## Implementation notes

* **Model.** Valuations and partial allocations are `ValuationProfile` and `PartialAllocation`
  of `MathlibExt.GameTheory.FairDivision.PartialEFXAllocation`: nonnegative monotone valuations
  with `v i ∅ = 0`, and pairwise disjoint bundles. A partial allocation is EFX when
  `(partialEFXPredicate v X).1` holds.
* **The smallest envied size.** `minEnviedCard v X S` is the infimum of the sizes of the subsets
  of `S` that some agent envies, so it is `0` when no agent envies `S`, a case in which the source
  leaves it undefined. As `v k ∅ = 0`, an envied set is nonempty, so the infimum is positive
  exactly when some agent envies `S`, and `IsMostEnviousAgent` asks for this explicitly.
* **Cycles.** A directed cycle `i₁ → ⋯ → iₖ → i₁` is the list `[i₁, …, iₖ]` of distinct agents
  with an arc from each `i` in it to `c.formPerm i` (Mathlib's `List.formPerm` sends `iₗ` to
  `iₗ₊₁` and `iₖ` to `i₁`). The envy graph has no loops, so its directed cycles have length at
  least `2`. Acyclicity is main's `Digraph.IsAcyclic`: no agent reaches itself by a directed walk
  of positive length. A closed walk is reduced to a directed cycle by main's
  `Indivisible.walk_contains_cycle`, applied to the valuation matrix `w i j = v i (X j)` and the
  identity allocation, as main's `EnvyCycleElimination.exists_source_or_cycle` does.
* **Main's envy-cycle rotations.** Main's `Indivisible.rotateAlloc` rotates complete allocations
  for additive valuations, preserving EF1 (`Indivisible.rotate_isEF1`). Main's
  `MathlibExt.GameTheory.FairDivision.EnvyCycleElimination` has envy cycles (`Cycle`, indexed by
  `ZMod`) and their rotation (`reassign`) for partial allocations encoded as `A : γ → Option ι`
  with real-valued valuations, proves that rotation preserves EF1, and bounds the rotations by the
  number of envy edges, which each rotation decreases (`Cycle.card_envyEdges_lt`). Neither is
  stated on `PartialAllocation` and `ValuationProfile`, the model of `partialEFXPredicate`, and
  neither states EFX preservation or the strict gains on the cycle.
* **Reaching an acyclic envy graph.** Each rotation strictly increases the sum of the agents'
  values, and rotations only permute the bundles, of which there are finitely many permutations;
  the proof inducts on the number of permutations of the bundles of `X` with a larger sum.
* **Related notions.** The most envious agents here are those of Chaudhury, Garg and Mehlhorn,
  through the smallest envied size. Chaudhury, Kavitha, Mehlhorn and Sgouritsa call an agent most
  envious of `S` when it envies an inclusion-wise minimal envied subset of `S`, a weaker
  condition.

## References

* B. R. Chaudhury, T. Kavitha, K. Mehlhorn and A. Sgouritsa, *A little charity guarantees almost
  envy-freeness*, SIAM Journal on Computing 50(4) (2021), 1336–1358 (SODA 2020); numbering of
  arXiv:1907.04596v3 (the version read).
* B. R. Chaudhury, J. Garg and K. Mehlhorn, *EFX exists for three agents*, Journal of the ACM
  71(1) (2024), 1–27 (EC 2020); numbering of arXiv:2002.05119v3 (the version read).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.EnvyGraph

open Finset MathlibExt.GameTheory.FairDivision.PartialEFXAllocation

variable {ι γ : Type*}

/-- **Envy graph.** For valuations `v` and a partial allocation `X`, the envy graph `envyGraph v X`
is the directed graph on the agents with an arc `i → j` exactly when `v i (X i) < v i (X j)`,
that is, when agent `i` envies the bundle of agent `j`.

Source's version: Chaudhury, Kavitha, Mehlhorn and Sgouritsa define it for an allocation with
an unallocated pool, with an edge from `i` to `j` exactly when `v i (X i) < v i (X j)`; Chaudhury,
Garg and Mehlhorn define it for three agents with additive valuations.

Source: B. R. Chaudhury, T. Kavitha, K. Mehlhorn and A. Sgouritsa, *A little charity guarantees
almost envy-freeness*, SIAM Journal on Computing 50(4) (2021), 1336–1358; numbering of
arXiv:1907.04596v3 (the version read): Definition 1 (p. 8).

Source: B. R. Chaudhury, J. Garg and K. Mehlhorn, *EFX exists for three agents*, Journal of the
ACM 71(1) (2024), 1–27; numbering of arXiv:2002.05119v3 (the version read): the envy graph
$E_X$, §2 (p. 7). -/
def envyGraph (v : ValuationProfile ι γ) (X : PartialAllocation ι γ) : Digraph ι where
  Adj i j := v.val i (X.val i) < v.val i (X.val j)

/-- **Smallest envied subset size.** For valuations `v`, a partial allocation `X` and a set `S`
of goods, `minEnviedCard v X S` is the smallest size of a subset `Z ⊆ S` such that
`v k (X k) < v k Z` for some agent `k`, and `0` if no agent envies any subset of `S`.

Source's version: Chaudhury, Garg and Mehlhorn define $\kappa_X(S)$, for three agents with
additive valuations and a set `S` that some agent envies, as the least $\kappa_X(i, S)$ over the
agents `i` that envy `S`, where $\kappa_X(i, S)$ is the smallest size of a subset of `S` that `i`
envies. Here it is stated for monotone valuations and any number of agents, which gives the same
value, and with the value `0` when no agent envies `S`, a case in which the source leaves it
undefined.

Source: B. R. Chaudhury, J. Garg and K. Mehlhorn, *EFX exists for three agents*, Journal of the
ACM 71(1) (2024), 1–27; numbering of arXiv:2002.05119v3 (the version read): most envious agent,
§2 (p. 6). -/
noncomputable def minEnviedCard (v : ValuationProfile ι γ) (X : PartialAllocation ι γ)
    (S : Finset γ) : ℕ :=
  sInf {n | ∃ Z ⊆ S, Z.card = n ∧ ∃ k, v.val k (X.val k) < v.val k Z}

/-- **Most envious agent.** For valuations `v`, a partial allocation `X` and a set `S` of goods
that some agent envies, agent `i` is a most envious agent of `S` when some `Z ⊆ S` with
`Z.card = minEnviedCard v X S` satisfies `v i (X i) < v i Z`.

Source's version: Chaudhury, Garg and Mehlhorn define the set $A_X(S)$ of the most envious agents
of a set `S` that some agent envies, for three agents with additive valuations, as the agents `i`
that envy `S` with $\kappa_X(i, S) = \kappa_X(S)$. For monotone valuations this is the condition
here, which is stated for any number of agents. Chaudhury, Kavitha, Mehlhorn and Sgouritsa, who
introduce the notion, call `i` most envious of `S` when it envies an inclusion-wise minimal envied
subset of `S`.

Source: B. R. Chaudhury, J. Garg and K. Mehlhorn, *EFX exists for three agents*, Journal of the
ACM 71(1) (2024), 1–27; numbering of arXiv:2002.05119v3 (the version read): most envious agent,
§2 (p. 6). -/
def IsMostEnviousAgent (v : ValuationProfile ι γ) (X : PartialAllocation ι γ) (S : Finset γ)
    (i : ι) : Prop :=
  (∃ k, v.val k (X.val k) < v.val k S) ∧
    ∃ Z ⊆ S, Z.card = minEnviedCard v X S ∧ v.val i (X.val i) < v.val i Z

/-- **Champion.** For valuations `v` and a partial allocation `X`, agent `j` champions an
unallocated good `g` with respect to agent `i` when `g` lies in the pool `unallocatedPool X` and
`j` is a most envious agent of `insert g (X i)`.

Source's version: Chaudhury, Garg and Mehlhorn, for three agents with additive valuations, say
that `i` champions `j` (with respect to an unallocated good `g`) when `i` is a most envious agent
of $X_j \cup \{g\}$; the roles of `i` and `j` are exchanged here, as on the page, which states
it for monotone valuations and any number of agents.

Source: B. R. Chaudhury, J. Garg and K. Mehlhorn, *EFX exists for three agents*, Journal of the
ACM 71(1) (2024), 1–27; numbering of arXiv:2002.05119v3 (the version read): champions and the
champion graph, §2 (p. 6). -/
def Champions [Fintype ι] [Fintype γ] [DecidableEq γ] (v : ValuationProfile ι γ)
    (X : PartialAllocation ι γ) (j i : ι) (g : γ) : Prop :=
  g ∈ unallocatedPool X ∧ IsMostEnviousAgent v X (insert g (X.val i)) j

section Rotation

variable [DecidableEq ι]

-- The rotation of `X` along `c`: each agent `i` gets the bundle of `c.formPerm i`, so each agent
-- of `c` gets the bundle of the next one and every other agent keeps its bundle.
def rotate (X : PartialAllocation ι γ) (c : List ι) : PartialAllocation ι γ :=
  ⟨fun i => X.val (c.formPerm i), fun _ _ hij => X.property ((c.formPerm).injective.ne hij)⟩

-- One rotation of the bundles along a directed cycle `i₁ → ⋯ → iₖ → i₁` of the envy graph, given
-- as the nonempty list `c = [i₁, …, iₖ]` of distinct agents with an arc from each `i` in it to
-- `c.formPerm i`.
def IsRotationStep (v : ValuationProfile ι γ) (X Y : PartialAllocation ι γ) : Prop :=
  ∃ c : List ι, c ≠ [] ∧ (c.Nodup ∧ ∀ i ∈ c, (envyGraph v X).Adj i (c.formPerm i)) ∧
    Y = rotate X c

theorem rotate_val (X : PartialAllocation ι γ) (c : List ι) (i : ι) :
    (rotate X c).val i = X.val (c.formPerm i) :=
  rfl

theorem rotate_val_of_notMem (X : PartialAllocation ι γ) {c : List ι} {i : ι} (hi : i ∉ c) :
    (rotate X c).val i = X.val i := by
  rw [rotate_val, List.formPerm_apply_of_notMem hi]

-- Along a directed cycle of the envy graph, every agent weakly gains, an agent of the cycle
-- strictly.
private theorem le_rotate {v : ValuationProfile ι γ} {X : PartialAllocation ι γ} {c : List ι}
    (hc : ∀ i ∈ c, (envyGraph v X).Adj i (c.formPerm i)) (i : ι) :
    v.val i (X.val i) ≤ v.val i ((rotate X c).val i) := by
  by_cases hi : i ∈ c
  · exact (hc i hi).le
  · rw [rotate_val_of_notMem X hi]

-- Rotation only permutes the bundles, so it keeps their union.
private theorem biUnion_rotate [Fintype ι] [DecidableEq γ] (X : PartialAllocation ι γ)
    (c : List ι) : univ.biUnion (rotate X c).val = univ.biUnion X.val := by
  ext g
  simp only [mem_biUnion, mem_univ, true_and, rotate_val]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨c.formPerm.symm j, by rwa [Equiv.apply_symm_apply]⟩

/-- **Envy-cycle rotation preserves EFX and weakly improves every agent.** Let `X` be an EFX
partial allocation for valuations `v`, that is, `v i ((X j).erase g) ≤ v i (X i)` for all agents
`i`, `j` and every `g ∈ X j`, and let `c = [i₁, …, iₖ]` be a directed cycle
`i₁ → ⋯ → iₖ → i₁` of its envy graph: distinct agents with an arc from each `i` in `c` to
`c.formPerm i`, the next agent of `c` (the last wrapping to the first). Let `rotate X c` give each
`iₗ` the bundle of `iₗ₊₁` (indices modulo `k`) and keep all other bundles. Then `rotate X c` is
EFX, `v i (X i) ≤ v i (rotate X c i)` for every agent `i`, with strict inequality for the agents
of `c`, the multiset of bundles is unchanged, and so is the pool of unallocated goods.

Source's version: Chaudhury, Kavitha, Mehlhorn and Sgouritsa state that the rotated allocation is
EFX and has a larger social welfare $\sum_i v_i(X_i)$; their proof shows that every agent weakly
gains, every agent of the cycle strictly, and that the rotated allocation is a permutation of `X`.
The pool is kept by the construction.

Source: B. R. Chaudhury, T. Kavitha, K. Mehlhorn and A. Sgouritsa, *A little charity guarantees
almost envy-freeness*, SIAM Journal on Computing 50(4) (2021), 1336–1358; numbering of
arXiv:1907.04596v3 (the version read): Lemma 2 and its proof (pp. 8–9). -/
theorem rotate_spec [Fintype ι] [Fintype γ] [DecidableEq γ] {v : ValuationProfile ι γ}
    {X : PartialAllocation ι γ} (hX : (partialEFXPredicate v X).1) {c : List ι}
    (hc : c.Nodup ∧ ∀ i ∈ c, (envyGraph v X).Adj i (c.formPerm i)) :
    (partialEFXPredicate v (rotate X c)).1 ∧
      (∀ i, v.val i (X.val i) ≤ v.val i ((rotate X c).val i)) ∧
      (∀ i ∈ c, v.val i (X.val i) < v.val i ((rotate X c).val i)) ∧
      Multiset.map (rotate X c).val univ.val = Multiset.map X.val univ.val ∧
      unallocatedPool (rotate X c) = unallocatedPool X := by
  refine ⟨(partialEFXPredicate v (rotate X c)).2.2 fun i j g hg => ?_, le_rotate hc.2,
    fun i hi => hc.2 i hi, ?_, ?_⟩
  · rw [rotate_val] at hg ⊢
    exact ((partialEFXPredicate v X).2.1 hX i _ g hg).trans (le_rotate hc.2 i)
  · change Multiset.map (X.val ∘ c.formPerm) univ.val = _
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  · rw [unallocatedPool, unallocatedPool, biUnion_rotate]

-- The values `v i (X j)`, as the valuation matrix of main's envy graph of the identity
-- allocation, whose envy relation is the envy graph of `X`.
private noncomputable def envyMatrix (v : ValuationProfile ι γ) (X : PartialAllocation ι γ) :
    ι → ι → ℝ := fun i j => v.val i (X.val j)

private theorem envy_envyMatrix_iff [Fintype ι] {v : ValuationProfile ι γ}
    {X : PartialAllocation ι γ} {i j : ι} :
    Indivisible.Envy (envyMatrix v X) id i j ↔ (envyGraph v X).Adj i j := by
  have hb : ∀ k : ι, Indivisible.bundle (id : ι → ι) k = {k} := fun k => by
    ext l
    simp [Indivisible.bundle]
  simp only [Indivisible.Envy, Indivisible.value, hb, Indivisible.bundleValue_singleton,
    envyMatrix]
  exact NNReal.coe_lt_coe

/-- **A directed cycle from a closed walk.** For finitely many agents, if the envy graph of a
partial allocation `X` is not acyclic, that is, some agent reaches itself by a directed walk of
positive length, then it has a directed cycle: a nonempty list `c` of distinct agents with an arc
from each `i` in `c` to `c.formPerm i`, the next agent of `c` (the last wrapping to the first).

The proof applies main's `Indivisible.walk_contains_cycle` to the valuation matrix
`w i j = v i (X j)` and the identity allocation, whose envy relation is the envy graph of `X`. -/
theorem exists_cycle_of_not_isAcyclic [Finite ι] {v : ValuationProfile ι γ}
    {X : PartialAllocation ι γ} (h : ¬ (envyGraph v X).IsAcyclic) :
    ∃ c : List ι, c ≠ [] ∧ c.Nodup ∧ ∀ i ∈ c, (envyGraph v X).Adj i (c.formPerm i) := by
  have := Fintype.ofFinite ι
  simp only [Digraph.IsAcyclic, not_forall, not_not] at h
  obtain ⟨a, ha⟩ := h
  -- The closed walk `a → b → ⋯ → a`, as a list.
  obtain ⟨b, hab, hba⟩ := Relation.TransGen.head'_iff.1 ha
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hba
  have hwc : List.IsChain (envyGraph v X).Adj (a :: b :: l) := List.IsChain.cons_cons hab hl
  have hlen : 2 ≤ (a :: b :: l).length := by simp
  have hclose : (a :: b :: l)[0]'(by omega) =
      (a :: b :: l)[(a :: b :: l).length - 1]'(by omega) := by
    have h1 := List.getLast_eq_getElem (l := a :: b :: l) (by simp)
    rw [List.getLast_cons (by simp), hlast] at h1
    rw [← h1]
    rfl
  let p : ℕ → ι := fun k => (a :: b :: l).getD k a
  have hp : ∀ k (hk : k < (a :: b :: l).length), p k = (a :: b :: l)[k] := fun k hk => by
    simp only [p, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  obtain ⟨m, cz, hm, hinj, henvy⟩ := Indivisible.walk_contains_cycle (envyMatrix v X) id
    ((a :: b :: l).length - 1) p
    (fun k hk => by
      rw [hp k (by omega), hp (k + 1) (by omega)]
      exact envy_envyMatrix_iff.2 (hwc.getElem k (by omega)))
    (by rw [hp _ (by omega), hp 0 (by omega)]; exact hclose.symm) (by omega)
  -- The cycle `cz : ZMod m → ι`, as a list.
  have hcast : ∀ k : Fin m, ((k.val : ZMod m)).val = k.val := fun k =>
    ZMod.val_natCast_of_lt k.isLt
  have hf : Function.Injective fun k : Fin m => cz (k.val : ZMod m) := fun x y hxy => by
    have h1 := congrArg ZMod.val (hinj hxy)
    rw [hcast, hcast] at h1
    exact Fin.ext h1
  refine ⟨List.ofFn fun k : Fin m => cz (k.val : ZMod m), by simp [List.ofFn_eq_nil_iff]; omega,
    List.nodup_ofFn.2 hf, fun x hx => ?_⟩
  obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  have hlen' : (List.ofFn fun k : Fin m => cz (k.val : ZMod m)).length = m := List.length_ofFn
  have hk : k.val < (List.ofFn fun k : Fin m => cz (k.val : ZMod m)).length := by
    rw [hlen']
    exact k.isLt
  have hget := List.formPerm_apply_getElem _ (List.nodup_ofFn.2 hf) k.val hk
  simp only [List.getElem_ofFn, hlen'] at hget
  rw [hget]
  have hnext : (((k.val + 1) % m : ℕ) : ZMod m) = (k.val : ZMod m) + 1 := by
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
  rw [hnext]
  exact envy_envyMatrix_iff.1 (henvy _)

-- The sum of the agents' values for their bundles.
private noncomputable def welfare [Fintype ι] (v : ValuationProfile ι γ)
    (Y : ι → Finset γ) : NNReal :=
  ∑ i, v.val i (Y i)

-- A rotation along a directed cycle of the envy graph strictly increases the sum of the values.
private theorem welfare_lt_rotate [Fintype ι] {v : ValuationProfile ι γ}
    {X : PartialAllocation ι γ} {c : List ι} (hne : c ≠ [])
    (hc : ∀ i ∈ c, (envyGraph v X).Adj i (c.formPerm i)) :
    welfare v X.val < welfare v (rotate X c).val := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil c hne
  exact Finset.sum_lt_sum (fun j _ => le_rotate hc j) ⟨i, mem_univ i, hc i hi⟩

/-- **Envy-cycle elimination reaches an acyclic envy graph.** For valuations `v` and an EFX partial
allocation `X`, there is a partial allocation `Y` reached from `X` by finitely many rotations
along directed cycles of the envy graph (`IsRotationStep`), such that `Y` is EFX, the envy graph
of `Y` is acyclic (main's `Digraph.IsAcyclic`: no agent reaches itself by a directed walk of
positive length), and `v i (X i) ≤ v i (Y i)` for every agent `i`.

Source's version: Chaudhury, Kavitha, Mehlhorn and Sgouritsa note after their Definition 1 that
cycles can be removed from the envy graph without losing the EFX property (by their Lemma 2), so
that the envy graph can be kept acyclic. Their Lemma 2 gives the strict increase of the social
welfare $\sum_i v_i(X_i)$ under a rotation; the induction that ends the rotations is derived here.

Source: B. R. Chaudhury, T. Kavitha, K. Mehlhorn and A. Sgouritsa, *A little charity guarantees
almost envy-freeness*, SIAM Journal on Computing 50(4) (2021), 1336–1358; numbering of
arXiv:1907.04596v3 (the version read): the remark after Definition 1, and Lemma 2 (p. 8). -/
theorem exists_reflTransGen_isRotationStep [Fintype ι] [Fintype γ] [DecidableEq γ]
    {v : ValuationProfile ι γ} {X : PartialAllocation ι γ} (hX : (partialEFXPredicate v X).1) :
    ∃ Y, Relation.ReflTransGen (IsRotationStep v) X Y ∧ (partialEFXPredicate v Y).1 ∧
      (envyGraph v Y).IsAcyclic ∧ ∀ i, v.val i (X.val i) ≤ v.val i (Y.val i) := by
  classical
  -- The permutations of the bundles of `X` whose sum of values exceeds that of `Y`.
  let above : NNReal → Finset (Equiv.Perm ι) := fun w =>
    univ.filter fun σ => w < welfare v (X.val ∘ σ)
  suffices h : ∀ n, ∀ Y : PartialAllocation ι γ, (above (welfare v Y.val)).card = n →
      (∃ τ : Equiv.Perm ι, Y.val = X.val ∘ τ) → (partialEFXPredicate v Y).1 →
      (∀ i, v.val i (X.val i) ≤ v.val i (Y.val i)) →
      ∃ Z, Relation.ReflTransGen (IsRotationStep v) Y Z ∧ (partialEFXPredicate v Z).1 ∧
        (envyGraph v Z).IsAcyclic ∧ ∀ i, v.val i (X.val i) ≤ v.val i (Z.val i) by
    exact h _ X rfl ⟨1, rfl⟩ hX fun _ => le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y hn ⟨τ, hτ⟩ hY hXY
  by_cases hacyc : (envyGraph v Y).IsAcyclic
  · exact ⟨Y, Relation.ReflTransGen.refl, hY, hacyc, hXY⟩
  · obtain ⟨c, hne, hc⟩ := exists_cycle_of_not_isAcyclic hacyc
    obtain ⟨hY', hle, -, -, -⟩ := rotate_spec hY hc
    have hlt := welfare_lt_rotate hne hc.2
    have hτ' : (rotate Y c).val = X.val ∘ (τ * c.formPerm) := by
      funext i
      simp [rotate_val, hτ]
    have hsub : above (welfare v (rotate Y c).val) ⊂ above (welfare v Y.val) := by
      refine Finset.ssubset_iff_of_subset (fun σ hσ => ?_) |>.2 ⟨τ * c.formPerm, ?_, ?_⟩
      · simp only [above, mem_filter, mem_univ, true_and] at hσ ⊢
        exact hlt.trans hσ
      · exact Finset.mem_filter.2 ⟨mem_univ _, hτ' ▸ hlt⟩
      · intro hmem
        have h := (Finset.mem_filter.1 hmem).2
        rw [← hτ'] at h
        exact lt_irrefl _ h
    obtain ⟨Z, hYZ, hZ, hZc, hXZ⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) (rotate Y c) rfl
      ⟨τ * c.formPerm, hτ'⟩ hY' fun i => (hXY i).trans (hle i)
    exact ⟨Z, Relation.ReflTransGen.head ⟨c, hne, hc, rfl⟩ hYZ, hZ, hZc, hXZ⟩

end Rotation

end MathlibExt.GameTheory.FairDivision.EnvyGraph
