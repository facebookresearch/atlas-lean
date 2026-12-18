/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.CyclePacking
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.GroupTheory.Perm.List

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
* `isPackable_iff_exists_isAllocation`: a finite set of vertices is the set of vertices on the
  exchanges of an allocation whose exchanges have size at most `k` exactly when it is the vertex
  set of a family of vertex-disjoint cycles of lengths between `2` and `k`, in the
  successor-permutation form of `MathlibExt.Combinatorics.CyclePacking.IsPackable`.

## Implementation notes

The compatibility graph `D(V)` is a directed graph on all of `P × D` whose edges join pairs of `V`,
so that its exchanges use pairs of `V` only (`IsExchange.mem_of_mem`), and the allocations in a
pool `V_h ⊆ V` are the allocations of `D(V_h)`, which are allocations of `D(V)` too
(`compatibilityGraph_mono`, `IsAllocation.mono`). In an exchange pool the condition that the ends
of an edge be distinct pairs holds by itself (`IsExchangePool.compatibilityGraph_adj_iff`).

An exchange is a list, as in the source, so that its rotations are different lists; two of them
never lie in one allocation, since they share their vertices. The closing edge from the last vertex
to the first is written with indices taken modulo the length; `isExchange_iff_chain` restates the
edge condition with `Cycle.Chain`. `MathlibExt.Combinatorics.CyclePacking` records vertex-disjoint
cycles of bounded length as a successor permutation instead, and
`isPackable_iff_exists_isAllocation` shows that both describe the same vertex sets.

The definitions take any size limit `k : ℕ`; below `2`, the only allocation within the limit is
empty. The source fixes `k > 0`, takes each patient and each donor to belong to a single pair, and
takes the pools of a program to consist of incompatible pairs; the definitions here need none of
these. In the source every exchange has size at most `k`; here the limit bounds the allocations
that `k`-efficiency and `k`-maximality compare, and the hospitals' own allocations in individual
rationality, which is defined for every allocation `M` in `V`.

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

Source: introduced here, for the exchanges of [I. Ashlagi and A. E. Roth, *Free riding and
participation in large scale, multi-hospital kidney exchange*
(§2.1, p. 822)][ashlagi2014freeriding], which are defined there in the compatibility graph of an
exchange pool. -/
def IsExchange (G : Digraph α) (c : List α) : Prop :=
  2 ≤ c.length ∧ c.Nodup ∧ ∀ i (hi : i < c.length),
    G.Adj c[i] (c[(i + 1) % c.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))

/-- **Allocation in a kidney exchange graph.** An allocation in a directed graph $G$ is a finite
set $M$ of exchanges of $G$ such that no vertex lies on two different exchanges of $M$; an exchange
of $G$ is a list $v_1, \dots, v_l$ of $l \ge 2$ distinct vertices in which $v_i$ has an edge of $G$
to $v_{i+1}$ for every $i < l$, and $v_l$ has an edge of $G$ to $v_1$.

Source: introduced here, for the allocations of [I. Ashlagi and A. E. Roth, *Free riding and
participation in large scale, multi-hospital kidney exchange*
(§2.1, p. 822)][ashlagi2014freeriding], which are defined there in the compatibility graph of an
exchange pool. -/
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

Source: introduced here, for the exchange pools of [I. Ashlagi and A. E. Roth, *Free riding and
participation in large scale, multi-hospital kidney exchange*
(§2.1, p. 822)][ashlagi2014freeriding], in which each patient and each donor belong to a single
pair. -/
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

Source: introduced here, for the compatibility graph $D(V)$ of [I. Ashlagi and A. E. Roth, *Free
riding and participation in large scale, multi-hospital kidney exchange*
(§2.1, p. 822)][ashlagi2014freeriding], which is defined there for an exchange pool $V$, with the
pairs of $V$ as its vertices. -/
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

Source: introduced here, for the $k$-efficient allocations of [I. Ashlagi and A. E. Roth, *Free
riding and participation in large scale, multi-hospital kidney exchange*
(§2.1, pp. 822–823)][ashlagi2014freeriding], which are defined there for an exchange pool $V$ and a
size limit $k > 0$. -/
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

Source: introduced here, for the $k$-maximal allocations of [I. Ashlagi and A. E. Roth, *Free riding
and participation in large scale, multi-hospital kidney exchange*
(§2.1, pp. 822–823)][ashlagi2014freeriding], which are defined there for an exchange pool $V$ and a
size limit $k > 0$. -/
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

Source: introduced here, for the kidney exchange programs of [I. Ashlagi and A. E. Roth, *Free
riding and participation in large scale, multi-hospital kidney exchange*
(§2.1, p. 823)][ashlagi2014freeriding], which are defined there with finitely many hospitals, the
pool of each consisting of pairs whose donor is incompatible with their patient. -/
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

Source: introduced here, for the individually rational allocations of [I. Ashlagi and
A. E. Roth, *Free riding and participation in large scale, multi-hospital kidney exchange*
(§§2.1–2.2, pp. 822–823)][ashlagi2014freeriding], which are defined there for finitely many
hospitals whose pools consist of pairs whose donor is incompatible with their patient, every
exchange having size at most a fixed $k > 0$. -/
def IsIndividuallyRational [Fintype H] [DecidableEq P] [DecidableEq D]
    (X : KidneyExchangeProgram H P D) (compatible : D → P → Prop) (k : ℕ)
    (M : Finset (List (P × D))) : Prop :=
  IsAllocation (compatibilityGraph compatible X.pairs) M ∧
    ∀ h, ∀ Mₕ : Finset (List (P × D)), IsAllocation (compatibilityGraph compatible (X.pool h)) Mₕ →
      (∀ c ∈ Mₕ, c.length ≤ k) → ¬ (matched M (X.pool h)).card < (matched Mₕ (X.pool h)).card

end KidneyExchangeProgram

/-! ### Allocations as cycle packings -/

section CyclePacking

open Function

variable {G : Digraph α}

-- The edge condition of an exchange says that consecutive vertices in cyclic order, the last and
-- the first included, are joined by edges.
theorem isExchange_iff_chain {c : List α} :
    IsExchange G c ↔ 2 ≤ c.length ∧ c.Nodup ∧ Cycle.Chain G.Adj (c : Cycle α) := by
  unfold IsExchange
  refine and_congr_right fun hlen => and_congr_right fun _ => ?_
  have hc : c ≠ [] := by rintro rfl; simp at hlen
  rw [Cycle.chain_ne_nil _ hc, List.isChain_iff_getElem]
  constructor
  · intro h j hj
    rcases j with _ | i
    · have e : (c.length - 1 + 1) % c.length = 0 := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ c.length), Nat.mod_self]
      have := h (c.length - 1) (by omega)
      simp only [e] at this
      simpa [List.getLast_eq_getElem] using this
    · simp only [List.length_cons] at hj
      have e : (i + 1) % c.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      have := h i (by omega)
      simp only [e] at this
      simpa using this
  · intro h i hi
    by_cases hi' : i + 1 < c.length
    · have := h (i + 1) (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_succ] at this
      simpa [Nat.mod_eq_of_lt hi'] using this
    · have hi'' : i = c.length - 1 := by omega
      subst hi''
      have e : (c.length - 1 + 1) % c.length = 0 := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ c.length), Nat.mod_self]
      have := h 0 (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getLast_eq_getElem] at this
      simpa [e] using this

-- The cyclic permutation of an exchange moves each of its vertices along an edge.
theorem IsExchange.adj_formPerm [DecidableEq α] {c : List α} (hc : IsExchange G c) {x : α}
    (hx : x ∈ c) : G.Adj x (c.formPerm x) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.formPerm_apply_getElem c hc.2.1 i hi]
  exact hc.2.2 i hi

-- Under the cyclic permutation of an exchange, each of its vertices has the exchange's size as
-- minimal period.
theorem IsExchange.minimalPeriod_formPerm [DecidableEq α] {c : List α} (hc : IsExchange G c) {x : α}
    (hx : x ∈ c) : minimalPeriod c.formPerm x = c.length := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hpow : ∀ n, (⇑c.formPerm)^[n] c[i] = c[(i + n) % c.length]'(Nat.mod_lt _ (by omega)) := by
    intro n
    rw [← Equiv.Perm.coe_pow, List.formPerm_pow_apply_getElem c hc.2.1 n i hi]
  have hper : IsPeriodicPt c.formPerm c.length c[i] := by
    change (⇑c.formPerm)^[c.length] c[i] = c[i]
    rw [hpow]
    simp [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hpos : 0 < minimalPeriod c.formPerm c[i] := hper.minimalPeriod_pos (by omega)
  refine Nat.dvd_antisymm hper.minimalPeriod_dvd ?_
  have h := iterate_minimalPeriod (f := ⇑c.formPerm) (x := c[i])
  rw [hpow] at h
  have hidx := (hc.2.1.getElem_inj_iff).1 h
  apply Nat.dvd_of_mod_eq_zero
  have hr := Nat.mod_lt (minimalPeriod c.formPerm c[i]) (by omega : 0 < c.length)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hi] at hidx
  by_cases hlt : i + minimalPeriod c.formPerm c[i] % c.length < c.length
  · rw [Nat.mod_eq_of_lt hlt] at hidx
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hidx
    omega

-- A product of cyclic permutations of lists fixes every vertex on none of the lists.
private theorem prod_map_formPerm_apply_of_forall_notMem [DecidableEq α] (L : List (List α))
    {v : α} (hv : ∀ c ∈ L, v ∉ c) : (L.map List.formPerm).prod v = v := by
  induction L with
  | nil => simp
  | cons c₀ L ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      ih fun c hc => hv c (List.mem_cons_of_mem _ hc),
      List.formPerm_apply_of_notMem (hv c₀ List.mem_cons_self)]

-- For lists that pairwise share no vertex, the product of their cyclic permutations moves a vertex
-- of one of the lists as that list's cyclic permutation does.
private theorem prod_map_formPerm_apply_of_mem [DecidableEq α] (L : List (List α))
    (hL : L.Pairwise fun c c' => ∀ v ∈ c, v ∉ c') {c : List α} (hc : c ∈ L) {v : α}
    (hv : v ∈ c) : (L.map List.formPerm).prod v = c.formPerm v := by
  induction L with
  | nil => simp at hc
  | cons c₀ L ih =>
    rw [List.pairwise_cons] at hL
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [prod_map_formPerm_apply_of_forall_notMem L fun c' hc' => hL.1 c' hc' v hv]
    · rw [ih hL.2 hc]
      apply List.formPerm_apply_of_notMem
      intro hmem
      exact hL.1 c hc _ hmem (List.formPerm_apply_mem_of_mem hv)

-- The pairs matched by an allocation whose exchanges have size at most `k` form a set that cycles
-- of lengths between `2` and `k` pack.
theorem isPackable_of_isAllocation {M : Finset (List α)} (hM : IsAllocation G M) {k : ℕ}
    (hk : ∀ c ∈ M, c.length ≤ k) {S : Finset α} (hS : ∀ v, v ∈ S ↔ ∃ c ∈ M, v ∈ c) :
    Combinatorics.CyclePacking.IsPackable G k (S : Set α) := by
  classical
  rw [Combinatorics.CyclePacking.isPackable_iff_exists_perm]
  have hpw : M.toList.Pairwise fun c c' => ∀ v ∈ c, v ∉ c' :=
    (Finset.nodup_toList M).pairwise_of_forall_ne fun c hc c' hc' hne =>
      hM.2 c (Finset.mem_toList.1 hc) c' (Finset.mem_toList.1 hc') hne
  refine ⟨(M.toList.map List.formPerm).prod, fun v hv => ?_, fun v hv => ?_⟩
  · refine prod_map_formPerm_apply_of_forall_notMem _ fun c hc hvc => hv ?_
    exact Finset.mem_coe.2 ((hS v).2 ⟨c, Finset.mem_toList.1 hc, hvc⟩)
  · obtain ⟨c, hcM, hvc⟩ := (hS v).1 (Finset.mem_coe.1 hv)
    have hex := hM.1 c hcM
    have hagree : ∀ x ∈ c, (M.toList.map List.formPerm).prod x = c.formPerm x :=
      fun x hx => prod_map_formPerm_apply_of_mem _ hpw (Finset.mem_toList.2 hcM) hx
    have hmem : ∀ n, (⇑c.formPerm)^[n] v ∈ c := by
      intro n
      induction n with
      | zero => exact hvc
      | succ n ih =>
        rw [iterate_succ_apply']
        exact List.formPerm_apply_mem_of_mem ih
    have hit : ∀ n, (⇑(M.toList.map List.formPerm).prod)^[n] v = (⇑c.formPerm)^[n] v := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterate_succ_apply', iterate_succ_apply', ih, hagree _ (hmem n)]
    have hper :
        minimalPeriod (M.toList.map List.formPerm).prod v = minimalPeriod c.formPerm v := by
      rw [minimalPeriod_eq_minimalPeriod_iff]
      intro n
      simp only [IsPeriodicPt, IsFixedPt, hit]
    rw [hagree v hvc, hper, hex.minimalPeriod_formPerm hvc]
    exact ⟨hex.adj_formPerm hvc, hex.1, hk c hcM⟩

-- Conversely, each finite set that cycles of lengths between `2` and `k` pack is the set of pairs
-- matched by an allocation whose exchanges have size at most `k`: one exchange per cycle.
theorem exists_isAllocation_of_isPackable {k : ℕ} {S : Finset α}
    (h : Combinatorics.CyclePacking.IsPackable G k (S : Set α)) :
    ∃ M : Finset (List α), IsAllocation G M ∧ (∀ c ∈ M, c.length ≤ k) ∧
      ∀ v, v ∈ S ↔ ∃ c ∈ M, v ∈ c := by
  classical
  rw [Combinatorics.CyclePacking.isPackable_iff_exists_perm] at h
  obtain ⟨τ, hfix, hτ⟩ := h
  have hmaps : ∀ x ∈ S, τ x ∈ S := by
    intro x hx
    by_contra hn
    have hx' : τ x = x := τ.injective (hfix (τ x) (by simpa using hn))
    exact hn (hx'.symm ▸ hx)
  have hiter : ∀ x ∈ S, ∀ n, (⇑τ)^[n] x ∈ S := by
    intro x hx n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [iterate_succ_apply']
      exact hmaps _ ih
  have hper : ∀ x ∈ S, x ∈ periodicPts τ := fun x hx =>
    minimalPeriod_pos_iff_mem_periodicPts.1 (by have := (hτ x (Finset.mem_coe.2 hx)).2.1; omega)
  -- A list for each cycle of `τ`.
  let lst : Cycle α → List α := fun s => Quotient.out s
  have hlst : ∀ s : Cycle α, ((lst s : List α) : Cycle α) = s := fun s => Quotient.out_eq s
  have hmemlst : ∀ v ∈ S, ∀ w, w ∈ lst (periodicOrbit τ v) ↔ ∃ n, (⇑τ)^[n] v = w := by
    intro v hv w
    rw [← Cycle.mem_coe_iff, hlst, mem_periodicOrbit_iff (hper v hv)]
  have hlen : ∀ v, (lst (periodicOrbit τ v)).length = minimalPeriod τ v := by
    intro v
    rw [← Cycle.length_coe, hlst, periodicOrbit_length]
  refine ⟨S.image fun v => lst (periodicOrbit τ v), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
    rw [isExchange_iff_chain, hlst, hlen]
    refine ⟨(hτ v (Finset.mem_coe.2 hv)).2.1, ?_, ?_⟩
    · rw [← Cycle.nodup_coe_iff, hlst]
      exact nodup_periodicOrbit
    · rw [periodicOrbit_chain' _ (hper v hv)]
      intro n
      rw [iterate_succ_apply']
      exact (hτ _ (Finset.mem_coe.2 (hiter v hv n))).1
  · intro c hc c' hc' hne w hw hw'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hc'
    apply hne
    obtain ⟨n, rfl⟩ := (hmemlst v hv w).1 hw
    obtain ⟨n', hn'⟩ := (hmemlst v' hv' _).1 hw'
    have e1 := periodicOrbit_apply_iterate_eq (hper v hv) n
    have e2 := periodicOrbit_apply_iterate_eq (hper v' hv') n'
    rw [hn'] at e2
    rw [← e1, e2]
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
    rw [hlen]
    exact (hτ v (Finset.mem_coe.2 hv)).2.2
  · intro w
    constructor
    · intro hw
      exact ⟨lst (periodicOrbit τ w), Finset.mem_image_of_mem _ hw, (hmemlst w hw w).2 ⟨0, rfl⟩⟩
    · rintro ⟨c, hc, hwc⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨n, rfl⟩ := (hmemlst v hv w).1 hwc
      exact hiter v hv n

/-- **Kidney exchange allocations are bounded cycle packings.** Let $G$ be a directed graph, $k$ a
natural number and $S$ a finite set of vertices of $G$. An allocation in $G$ is a finite set of
exchanges of $G$ no two of which share a vertex, an exchange being a list $v_1, \dots, v_l$ of
$l \ge 2$ distinct vertices in which $v_i$ has an edge of $G$ to $v_{i+1}$ for every $i < l$ and
$v_l$ has an edge of $G$ to $v_1$; its size is $l$. Then $S$ is the set of vertices that lie on the
exchanges of some allocation in $G$ whose exchanges all have size at most $k$ if and only if there
is a permutation $\sigma$ of $S$ such that every $v \in S$ has an edge of $G$ to $\sigma(v)$ and the
cycle of $\sigma$ through $v$ has length at least $2$ and at most $k$.

Source: derived here. -/
theorem isPackable_iff_exists_isAllocation (G : Digraph α) (k : ℕ) (S : Finset α) :
    Combinatorics.CyclePacking.IsPackable G k (S : Set α) ↔
      ∃ M : Finset (List α), IsAllocation G M ∧ (∀ c ∈ M, c.length ≤ k) ∧
        ∀ v, v ∈ S ↔ ∃ c ∈ M, v ∈ c :=
  ⟨exists_isAllocation_of_isPackable, fun ⟨_, hM, hk, hS⟩ => isPackable_of_isAllocation hM hk hS⟩

end CyclePacking

end MathlibExt.GameTheory.Matching.KidneyExchange
