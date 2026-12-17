/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Defs

/-!
# Kidney exchange pools, allocations and individual rationality

Ashlagi and Roth's model of multi-hospital kidney exchange. Patients and donors come from types
`P` and `D`, and `compatible d p` says that donor `d` can give a kidney to patient `p`; a
patient–donor pair is an element `(p, d)` of `P × D`.

* An exchange pool (`IsExchangePool`) is a finite set `V` of pairs whose donors are incompatible
  with their own patients, and its compatibility graph `D(V)` (`compatibilityGraph`) has an edge
  from `u` to `v` when `u` and `v` are distinct pairs of `V` and the donor of `u` is compatible
  with the patient of `v`.
* An exchange (`IsExchange`) in a directed graph is a list of at least two distinct vertices,
  each with an edge to the next and the last with an edge to the first; its size is its length.
  An allocation (`IsAllocation`) is a finite set of exchanges no two of which share a vertex,
  and `matched M V'` is the set `M(V')` of vertices of `V'` that lie on an exchange of `M`.
* For a size limit `k`, an allocation in `V` whose exchanges have size at most `k` is
  `k`-efficient (`IsKEfficient`) if no such allocation matches more pairs of `V`, and `k`-maximal
  (`IsKMaximal`) if no such allocation matches a strictly larger set of pairs of `V`. Every
  `k`-efficient allocation is `k`-maximal (`IsKEfficient.isKMaximal`).
* A kidney exchange program (`KidneyExchangeProgram`) gives hospitals pairwise disjoint pools
  `V_h`, with union `V` (`KidneyExchangeProgram.pairs`) when there are finitely many hospitals.
  An allocation `M` in `V` is individually rational
  (`KidneyExchangeProgram.IsIndividuallyRational`) if no hospital `h` has an allocation in its own
  pool, within the size limit, that matches more pairs of `V_h` than `M` does.

## Main definitions

* `IsExchangePool`, `compatibilityGraph`: exchange pools and their compatibility graphs.
* `IsExchange`, `IsAllocation`: exchanges and allocations in a directed graph.
* `IsKEfficient`, `IsKMaximal`: `k`-efficient and `k`-maximal allocations.
* `KidneyExchangeProgram`, `KidneyExchangeProgram.IsIndividuallyRational`: kidney exchange
  programs and their individually rational allocations.

## Main results

* `IsKEfficient.isKMaximal`: every `k`-efficient allocation is `k`-maximal.

## Implementation notes

The compatibility graph `D(V)` is a directed graph on all of `P × D` whose edges join pairs of `V`,
so that its exchanges and allocations use pairs of `V` only, and the allocations in a pool `V_h`
contained in `V` are the allocations of `D(V_h)`. An exchange is a list, as in the source, so that
its rotations are different lists; two of them never lie in one allocation, since they share their
vertices. The closing edge from the last vertex to the first is written with indices taken modulo
the length.

The definitions take any size limit `k : ℕ`; below `2`, the only allocation within the limit is
empty. The source fixes `k > 0`. It also takes each patient and each donor to belong to a single
pair, and the pools of a program to consist of incompatible pairs; the definitions here need
neither. In the source every exchange has size at most `k`; here the size limit applies to the
allocations compared, and individual rationality is defined for every allocation `M` in `V`, as the
deviations `M_h` are the allocations within the limit.

## References

* [I. Ashlagi and A. E. Roth, *Free riding and participation in large scale, multi-hospital
  kidney exchange* (§§2.1–2.2)][ashlagi2014freeriding]
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.KidneyExchange

variable {α P D H : Type*}

/-! ### Exchanges and allocations in a directed graph -/

/-- **Exchange in a kidney exchange graph.** An exchange in a directed graph $G$ is a list
$v_1, \dots, v_l$ of $l \ge 2$ distinct vertices of $G$ in which $v_i$ has an edge of $G$ to
$v_{i+1}$ for every $i < l$, and $v_l$ has an edge of $G$ to $v_1$. Its size is $l$, the length of
the list.

Source: [I. Ashlagi and A. E. Roth, *Free riding and participation in large scale, multi-hospital
kidney exchange* (§2.1, p. 822)][ashlagi2014freeriding], where the graph is the compatibility graph
of an exchange pool. -/
def IsExchange (G : Digraph α) (c : List α) : Prop :=
  2 ≤ c.length ∧ c.Nodup ∧ ∀ i (hi : i < c.length),
    G.Adj c[i] (c[(i + 1) % c.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))

/-- **Allocation in a kidney exchange graph.** An allocation in a directed graph $G$ is a finite
set $M$ of exchanges of $G$ such that no vertex lies on two different exchanges of $M$; an exchange
of $G$ is a list $v_1, \dots, v_l$ of $l \ge 2$ distinct vertices in which $v_i$ has an edge of $G$
to $v_{i+1}$ for every $i < l$, and $v_l$ has an edge of $G$ to $v_1$.

Source: [I. Ashlagi and A. E. Roth, *Free riding and participation in large scale, multi-hospital
kidney exchange* (§2.1, p. 822)][ashlagi2014freeriding], where the graph is the compatibility graph
of an exchange pool. -/
def IsAllocation (G : Digraph α) (M : Finset (List α)) : Prop :=
  (∀ c ∈ M, IsExchange G c) ∧ ∀ c ∈ M, ∀ c' ∈ M, c ≠ c' → ∀ v ∈ c, v ∉ c'

-- `matched M V'` is the set `M(V')` of the vertices of `V'` that lie on an exchange of `M`.
def matched [DecidableEq α] (M : Finset (List α)) (V' : Finset α) : Finset α :=
  V'.filter fun v => ∃ c ∈ M, v ∈ c

instance instDecidablePredIsExchange [DecidableEq α] (G : Digraph α) [DecidableRel G.Adj] :
    DecidablePred (IsExchange G) :=
  fun c => by unfold IsExchange; infer_instance

instance instDecidablePredIsAllocation [DecidableEq α] (G : Digraph α) [DecidableRel G.Adj] :
    DecidablePred (IsAllocation G) :=
  fun M => by unfold IsAllocation; infer_instance

@[simp]
theorem mem_matched [DecidableEq α] {M : Finset (List α)} {V' : Finset α} {v : α} :
    v ∈ matched M V' ↔ v ∈ V' ∧ ∃ c ∈ M, v ∈ c :=
  Finset.mem_filter

theorem matched_subset [DecidableEq α] (M : Finset (List α)) (V' : Finset α) :
    matched M V' ⊆ V' :=
  Finset.filter_subset _ _

theorem IsExchange.mono {G G' : Digraph α} (hG : G ≤ G') {c : List α} (hc : IsExchange G c) :
    IsExchange G' c :=
  ⟨hc.1, hc.2.1, fun i hi => hG (hc.2.2 i hi)⟩

theorem IsAllocation.mono {G G' : Digraph α} (hG : G ≤ G') {M : Finset (List α)}
    (hM : IsAllocation G M) : IsAllocation G' M :=
  ⟨fun c hc => (hM.1 c hc).mono hG, hM.2⟩

/-! ### Exchange pools and their compatibility graphs -/

/-- **Kidney exchange pool.** Given a compatibility relation saying which donors can give a kidney
to which patients, a finite set $V$ of patient–donor pairs $(p, d)$ is an exchange pool when the
donor of each pair of $V$ is incompatible with the patient of that pair.

Source: [I. Ashlagi and A. E. Roth, *Free riding and participation in large scale, multi-hospital
kidney exchange* (§2.1, p. 822)][ashlagi2014freeriding], which also takes each patient and each
donor to belong to a single pair. -/
def IsExchangePool (compatible : D → P → Prop) (V : Finset (P × D)) : Prop :=
  ∀ v ∈ V, ¬ compatible v.2 v.1

instance instDecidableIsExchangePool (compatible : D → P → Prop) [DecidableRel compatible]
    (V : Finset (P × D)) : Decidable (IsExchangePool compatible V) :=
  by unfold IsExchangePool; infer_instance

/-- **Compatibility graph of a kidney exchange pool.** Given a compatibility relation saying which
donors can give a kidney to which patients, and a finite set $V$ of patient–donor pairs $(p, d)$,
the compatibility graph $D(V)$ is the directed graph on patient–donor pairs with an edge from $u$
to $v$ exactly when $u$ and $v$ are distinct pairs of $V$ and the donor of $u$ is compatible with
the patient of $v$; pairs outside $V$ have no edges.

Source: [I. Ashlagi and A. E. Roth, *Free riding and participation in large scale, multi-hospital
kidney exchange* (§2.1, p. 822)][ashlagi2014freeriding], where $V$ is an exchange pool and the
vertices of $D(V)$ are the pairs of $V$. -/
def compatibilityGraph (compatible : D → P → Prop) (V : Finset (P × D)) : Digraph (P × D) where
  Adj u v := u ∈ V ∧ v ∈ V ∧ u ≠ v ∧ compatible u.2 v.1

instance instDecidableRelAdjCompatibilityGraph [DecidableEq P] [DecidableEq D]
    (compatible : D → P → Prop) [DecidableRel compatible] (V : Finset (P × D)) :
    DecidableRel (compatibilityGraph compatible V).Adj :=
  fun u v => by unfold compatibilityGraph; infer_instance

section CompatibilityGraph

variable {compatible : D → P → Prop} {V W : Finset (P × D)} {u v : P × D}

@[simp]
theorem compatibilityGraph_adj :
    (compatibilityGraph compatible V).Adj u v ↔ u ∈ V ∧ v ∈ V ∧ u ≠ v ∧ compatible u.2 v.1 :=
  Iff.rfl

theorem compatibilityGraph_mono (h : V ⊆ W) :
    compatibilityGraph compatible V ≤ compatibilityGraph compatible W :=
  fun _ _ huv => ⟨h huv.1, h huv.2.1, huv.2.2⟩

-- In an exchange pool no donor is compatible with its own patient, so between pairs of the pool
-- the edges of the compatibility graph are exactly the compatibilities.
theorem IsExchangePool.compatibilityGraph_adj_iff (hV : IsExchangePool compatible V) (hu : u ∈ V)
    (hv : v ∈ V) : (compatibilityGraph compatible V).Adj u v ↔ compatible u.2 v.1 := by
  refine ⟨fun h => h.2.2.2, fun h => ⟨hu, hv, ?_, h⟩⟩
  rintro rfl
  exact hV u hu h

-- Every pair on an exchange of the compatibility graph of `V` belongs to `V`.
theorem IsExchange.mem_of_mem {c : List (P × D)}
    (hc : IsExchange (compatibilityGraph compatible V) c) (hv : v ∈ c) : v ∈ V := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact (hc.2.2 i hi).1

end CompatibilityGraph

/-! ### Efficient and maximal allocations -/

/-- **$k$-efficient kidney exchange allocation.** Let $V$ be a finite set of patient–donor pairs,
with compatibility graph $D(V)$ for a compatibility relation between donors and patients: an edge
from $u$ to $v$ exactly when $u$ and $v$ are distinct pairs of $V$ and the donor of $u$ is
compatible with the patient of $v$. An allocation in $V$ is a finite set of exchanges of $D(V)$ no
two of which share a pair, an exchange being a list $v_1, \dots, v_l$ of $l \ge 2$ distinct pairs in
which $v_i$ has an edge to $v_{i+1}$ for every $i < l$ and $v_l$ has an edge to $v_1$; its size is
$l$. For an allocation $M$, $M(V)$ is the set of pairs of $V$ that lie on an exchange of $M$. For a
natural number $k$, the size limit, an allocation $M$ in $V$ whose exchanges all have size at most
$k$ is $k$-efficient if no allocation $M'$ in $V$ whose exchanges all have size at most $k$ has
$|M'(V)| > |M(V)|$.

Source: [I. Ashlagi and A. E. Roth, *Free riding and participation in large scale, multi-hospital
kidney exchange* (§2.1, p. 823)][ashlagi2014freeriding], where $V$ is an exchange pool and the size
limit is $k > 0$. -/
def IsKEfficient [DecidableEq P] [DecidableEq D] (compatible : D → P → Prop)
    (V : Finset (P × D)) (k : ℕ) (M : Finset (List (P × D))) : Prop :=
  IsAllocation (compatibilityGraph compatible V) M ∧ (∀ c ∈ M, c.length ≤ k) ∧
    ∀ M' : Finset (List (P × D)), IsAllocation (compatibilityGraph compatible V) M' →
      (∀ c ∈ M', c.length ≤ k) → ¬ (matched M V).card < (matched M' V).card

/-- **$k$-maximal kidney exchange allocation.** Let $V$ be a finite set of patient–donor pairs,
with compatibility graph $D(V)$ for a compatibility relation between donors and patients: an edge
from $u$ to $v$ exactly when $u$ and $v$ are distinct pairs of $V$ and the donor of $u$ is
compatible with the patient of $v$. An allocation in $V$ is a finite set of exchanges of $D(V)$ no
two of which share a pair, an exchange being a list $v_1, \dots, v_l$ of $l \ge 2$ distinct pairs in
which $v_i$ has an edge to $v_{i+1}$ for every $i < l$ and $v_l$ has an edge to $v_1$; its size is
$l$. For an allocation $M$, $M(V)$ is the set of pairs of $V$ that lie on an exchange of $M$. For a
natural number $k$, the size limit, an allocation $M$ in $V$ whose exchanges all have size at most
$k$ is $k$-maximal if no allocation $M'$ in $V$ whose exchanges all have size at most $k$ has
$M'(V) \supsetneq M(V)$.

Source: [I. Ashlagi and A. E. Roth, *Free riding and participation in large scale, multi-hospital
kidney exchange* (§2.1, p. 823)][ashlagi2014freeriding], where $V$ is an exchange pool and the size
limit is $k > 0$. -/
def IsKMaximal [DecidableEq P] [DecidableEq D] (compatible : D → P → Prop)
    (V : Finset (P × D)) (k : ℕ) (M : Finset (List (P × D))) : Prop :=
  IsAllocation (compatibilityGraph compatible V) M ∧ (∀ c ∈ M, c.length ≤ k) ∧
    ∀ M' : Finset (List (P × D)), IsAllocation (compatibilityGraph compatible V) M' →
      (∀ c ∈ M', c.length ≤ k) → ¬ matched M V ⊂ matched M' V

/-- **Every $k$-efficient kidney exchange allocation is $k$-maximal.** Let $V$ be a finite set of
patient–donor pairs, with compatibility graph $D(V)$ for a compatibility relation between donors
and patients: an edge from $u$ to $v$ exactly when $u$ and $v$ are distinct pairs of $V$ and the
donor of $u$ is compatible with the patient of $v$. An allocation in $V$ is a finite set of
exchanges of $D(V)$ no two of which share a pair, an exchange being a list $v_1, \dots, v_l$ of
$l \ge 2$ distinct pairs in which $v_i$ has an edge to $v_{i+1}$ for every $i < l$ and $v_l$ has an
edge to $v_1$; its size is $l$. For an allocation $M$, $M(V)$ is the set of pairs of $V$ that lie
on an exchange of $M$. Let $k$ be a natural number and $M$ an allocation in $V$ whose exchanges all
have size at most $k$. If no allocation $M'$ in $V$ whose exchanges all have size at most $k$ has
$|M'(V)| > |M(V)|$, then no such allocation $M'$ has $M'(V) \supsetneq M(V)$.

Source: [I. Ashlagi and A. E. Roth, *Free riding and participation in large scale, multi-hospital
kidney exchange* (§2.1, p. 823)][ashlagi2014freeriding], which states it for an exchange pool $V$
and a size limit $k > 0$. -/
theorem IsKEfficient.isKMaximal [DecidableEq P] [DecidableEq D] {compatible : D → P → Prop}
    {V : Finset (P × D)} {k : ℕ} {M : Finset (List (P × D))}
    (hM : IsKEfficient compatible V k M) : IsKMaximal compatible V k M :=
  ⟨hM.1, hM.2.1, fun M' hM' hk hsub => hM.2.2 M' hM' hk (Finset.card_lt_card hsub)⟩

/-! ### Kidney exchange programs and individual rationality -/

/-- **Kidney exchange program.** A kidney exchange program has a set $H$ of hospitals and gives each
hospital $h$ a pool $V_h$, a finite set of patient–donor pairs $(p, d)$, the pools of distinct
hospitals being disjoint.

Source: [I. Ashlagi and A. E. Roth, *Free riding and participation in large scale, multi-hospital
kidney exchange* (§2.1, p. 823)][ashlagi2014freeriding], with finitely many hospitals whose pools
consist of pairs whose donor is incompatible with their patient. -/
structure KidneyExchangeProgram (H P D : Type*) where
  /-- The pool of each hospital: a finite set of patient–donor pairs. -/
  pool : H → Finset (P × D)
  /-- The pools of distinct hospitals are disjoint. -/
  pairwise_disjoint_pool : Pairwise fun h h' => Disjoint (pool h) (pool h')

namespace KidneyExchangeProgram

-- The union `V` of the pools of a program with finitely many hospitals.
def pairs [Fintype H] [DecidableEq P] [DecidableEq D] (X : KidneyExchangeProgram H P D) :
    Finset (P × D) :=
  Finset.univ.biUnion X.pool

theorem pool_subset_pairs [Fintype H] [DecidableEq P] [DecidableEq D]
    (X : KidneyExchangeProgram H P D) (h : H) : X.pool h ⊆ X.pairs :=
  Finset.subset_biUnion_of_mem _ (Finset.mem_univ h)

/-- **Individually rational kidney exchange allocation.** Consider a kidney exchange program with
finitely many hospitals $h$, whose pools $V_h$ are pairwise disjoint finite sets of patient–donor
pairs, and let $V$ be the union of the pools. Fix a compatibility relation between donors and
patients. For a finite set $W$ of pairs, $D(W)$ is the directed graph with an edge from $u$ to $v$
exactly when $u$ and $v$ are distinct pairs of $W$ and the donor of $u$ is compatible with the
patient of $v$, and an allocation in $W$ is a finite set of exchanges of $D(W)$ no two of which
share a pair, an exchange being a list $v_1, \dots, v_l$ of $l \ge 2$ distinct pairs in which $v_i$
has an edge to $v_{i+1}$ for every $i < l$ and $v_l$ has an edge to $v_1$; its size is $l$. For an
allocation $M$ and a set $W'$ of pairs, $M(W')$ is the set of pairs of $W'$ that lie on an exchange
of $M$. For a natural number $k$, the size limit, an allocation $M$ in $V$ is individually rational
if no hospital $h$ has an allocation $M_h$ in its own pool $V_h$ whose exchanges all have size at
most $k$ and $|M_h(V_h)| > |M(V_h)|$.

Source: [I. Ashlagi and A. E. Roth, *Free riding and participation in large scale, multi-hospital
kidney exchange* (§2.2, p. 823)][ashlagi2014freeriding], with finitely many hospitals whose pools
consist of pairs whose donor is incompatible with their patient, and every exchange of size at most
a fixed $k > 0$. -/
def IsIndividuallyRational [Fintype H] [DecidableEq P] [DecidableEq D]
    (X : KidneyExchangeProgram H P D) (compatible : D → P → Prop) (k : ℕ)
    (M : Finset (List (P × D))) : Prop :=
  IsAllocation (compatibilityGraph compatible X.pairs) M ∧
    ∀ h, ∀ Mₕ : Finset (List (P × D)), IsAllocation (compatibilityGraph compatible (X.pool h)) Mₕ →
      (∀ c ∈ Mₕ, c.length ≤ k) → ¬ (matched M (X.pool h)).card < (matched Mₕ (X.pool h)).card

end KidneyExchangeProgram

end MathlibExt.GameTheory.Matching.KidneyExchange
