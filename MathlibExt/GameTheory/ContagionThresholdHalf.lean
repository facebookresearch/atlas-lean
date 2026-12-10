/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.NetworkCoordination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Morris's 1/2 bound on the contagion threshold

Let `G` be an infinite locally finite graph without isolated vertices. For a threshold
`q > 1/2`, no finite set of initial adopters makes every vertex adopt the new behavior
permanently, whether every vertex updates to its best response in each round or adopters keep the
new behavior. Hence the contagion threshold of `G` is at most `1/2`.

## Main results

* `contagionThreshold_le_half`: the bound.

The other declarations are helpers, each with a `--` comment: `bestResponseAfter` and
`IsBestResponseContagious`, contagion when every vertex updates to its best response in each
round; `neighborAdopters_mono`, `bestResponseStep_mono`, `bestResponseAfter_subset_adoptersAfter`
and `IsBestResponseContagious.isContagious`, which compare the two dynamics; and
`bestResponseStep_finite`, `adoptersAfter_finite` and `not_isContagious`, the bound for the
progressive dynamics.

## Implementation notes

* **Finiteness.** As no vertex is isolated and `q > 0`, a vertex at which adoption is a best
  response has an adopting neighbor, so the adopters after each progressive step lie among a
  finite set and the finitely many neighbors of its members (`adoptersAfter_finite`).
* **The boundary.** For a finite set `X`, the edges with one end in `X` and the other outside
  number `∑_{v ∈ X} |N(v) \ X|`. When a progressive step adds a nonempty set `B` to the adopters
  `A`, every new adopter `w` has `q · deg w ≤ |N(w) ∩ A|`, so more than half of its neighbors lie
  in `A`, as `q > 1/2` and `deg w > 0`. Its edges into `A` leave the boundary, and fewer edges,
  those to vertices outside `A ∪ B`, join it; counting the edges between `A` and `B` from both
  sides, the boundary drops. A natural number cannot drop forever, so the adopters stop growing
  at a finite set, which misses a vertex of the infinite graph.
* **The two dynamics.** Adoption as a best response is monotone in the adopters, so after `n`
  rounds the best-response adopters are among the progressive adopters
  (`bestResponseAfter_subset_adoptersAfter`), and a set contagious under the best-response
  dynamics is contagious under the progressive dynamics. Kleinberg's Theorem 2.1 states more:
  a finite set contagious under one of the two dynamics exists exactly when one contagious under
  the other exists. Only the inclusion is used here.

## References

* Jon Kleinberg, *Cascading Behavior in Networks: Algorithmic and Economic Issues*, in
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, Chapter 24, pp. 613–632 (not read); numbering of the author's
  version posted on J. Kleinberg's page at Cornell University (the version read): §2,
  Theorems 2.1 and 2.2.
* Stephen Morris, *Contagion*, Review of Economic Studies 67(1) (2000), 57–78 (not read).
-/

@[expose] public section

namespace MathlibExt.GameTheory.NetworkCoordination

open Finset

variable {V : Type*} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

-- The adopters after `n` synchronous best-response steps from `S`: in each step every vertex
-- adopts exactly when adoption is a best response, so adopters may also stop adopting.
def bestResponseAfter (q : ℝ) (S : Set V) : ℕ → Set V
  | 0 => S
  | n + 1 => bestResponseStep G q (bestResponseAfter q S n)

-- A seed set reaches every vertex permanently under best-response updates.
def IsBestResponseContagious (q : ℝ) (S : Set V) : Prop :=
  ∀ v, ∃ n, ∀ k ≥ n, v ∈ bestResponseAfter G q S k

-- More adopters give every vertex at least as many adopting neighbors.
theorem neighborAdopters_mono {S T : Set V} (h : S ⊆ T) (v : V) :
    neighborAdopters G S v ≤ neighborAdopters G T v := by
  classical
  unfold neighborAdopters
  exact card_le_card fun w hw => by
    simp only [mem_filter] at hw ⊢
    exact ⟨hw.1, h hw.2⟩

-- More adopters give a larger set of vertices at which adoption is a best response.
theorem bestResponseStep_mono (q : ℝ) {S T : Set V} (h : S ⊆ T) :
    bestResponseStep G q S ⊆ bestResponseStep G q T := fun v hv => by
  have hv' : q * (G.degree v : ℝ) ≤ neighborAdopters G S v := hv
  change q * (G.degree v : ℝ) ≤ neighborAdopters G T v
  exact hv'.trans (by exact_mod_cast neighborAdopters_mono G h v)

-- After `n` rounds, the best-response adopters are among the progressive adopters.
theorem bestResponseAfter_subset_adoptersAfter (q : ℝ) (S : Set V) (n : ℕ) :
    bestResponseAfter G q S n ⊆ adoptersAfter G q S n := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih => exact (bestResponseStep_mono G q ih).trans Set.subset_union_right

-- A set contagious under best-response updates is contagious under progressive updates.
theorem IsBestResponseContagious.isContagious {q : ℝ} {S : Set V}
    (h : IsBestResponseContagious G q S) : IsContagious G q S := fun v => by
  obtain ⟨n, hn⟩ := h v
  exact ⟨n, fun k hk => bestResponseAfter_subset_adoptersAfter G q S k (hn k hk)⟩

-- When no vertex is isolated and `q > 0`, every vertex at which adoption is a best response has
-- an adopting neighbor, so a finite adopter set gives a finite such set.
theorem bestResponseStep_finite (hiso : ∀ v, ¬G.IsIsolated v) {q : ℝ} (hq : 0 < q) {S : Set V}
    (hS : S.Finite) : (bestResponseStep G q S).Finite := by
  classical
  have hdeg : ∀ v, 0 < G.degree v := fun v => (G.degree_pos v).mpr (hiso v)
  refine (hS.biUnion fun x _ => (G.neighborSet x).toFinite).subset fun v hv => ?_
  have hv' : q * (G.degree v : ℝ) ≤ neighborAdopters G S v := hv
  have hpos : 0 < neighborAdopters G S v := by
    have h0 : (0 : ℝ) < q * G.degree v := mul_pos hq (by exact_mod_cast hdeg v)
    exact_mod_cast h0.trans_le hv'
  unfold neighborAdopters at hpos
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hx
  exact Set.mem_biUnion hx.2 ((G.mem_neighborSet x v).mpr hx.1.symm)

-- When no vertex is isolated and `q > 0`, the progressive adopters from a finite set stay finite.
theorem adoptersAfter_finite (hiso : ∀ v, ¬G.IsIsolated v) {q : ℝ} (hq : 0 < q) {S : Set V}
    (hS : S.Finite) (n : ℕ) : (adoptersAfter G q S n).Finite := by
  induction n with
  | zero => exact hS
  | succ n ih => exact ih.union (bestResponseStep_finite G hiso hq ih)

-- Adding to `A` a nonempty disjoint set `B` of vertices that each have more than half of their
-- neighbors in `A` lowers the number of edges leaving the set.
private theorem sum_card_filter_notMem_union_lt [DecidableEq V] {A B : Finset V}
    (hAB : Disjoint A B) (hB : B.Nonempty)
    (h : ∀ w ∈ B, G.degree w < 2 * ((G.neighborFinset w).filter (· ∈ A)).card) :
    ∑ v ∈ A ∪ B, ((G.neighborFinset v).filter (· ∉ A ∪ B)).card <
      ∑ v ∈ A, ((G.neighborFinset v).filter (· ∉ A)).card := by
  classical
  have split : ∀ v ∈ A, ((G.neighborFinset v).filter (· ∉ A)).card =
      ((G.neighborFinset v).filter (· ∉ A ∪ B)).card +
        ((G.neighborFinset v).filter (· ∈ B)).card := by
    intro v _
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun x _ h1 h2 => h1 (mem_union_right _ h2))]
    congr 1
    ext x
    simp only [mem_filter, mem_union, not_or]
    constructor
    · rintro ⟨hx, hxA⟩
      by_cases hxB : x ∈ B
      · exact Or.inr ⟨hx, hxB⟩
      · exact Or.inl ⟨hx, hxA, hxB⟩
    · rintro (⟨hx, hxA, -⟩ | ⟨hx, hxB⟩)
      · exact ⟨hx, hxA⟩
      · exact ⟨hx, disjoint_right.mp hAB hxB⟩
  have count : ∀ (X : Finset V) (v : V),
      ((G.neighborFinset v).filter (· ∈ X)).card = ∑ w ∈ X, if G.Adj v w then 1 else 0 := by
    intro X v
    have hX : (G.neighborFinset v).filter (· ∈ X) = X.filter (G.Adj v ·) := by
      ext w
      simp [and_comm]
    rw [hX, card_filter]
  have dc : ∑ v ∈ A, ((G.neighborFinset v).filter (· ∈ B)).card =
      ∑ w ∈ B, ((G.neighborFinset w).filter (· ∈ A)).card := by
    simp only [count]
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun v _ => by
      by_cases hvw : G.Adj v w
      · rw [ite_eq_left hvw, ite_eq_left hvw.symm]
      · rw [ite_eq_right hvw, ite_eq_right fun h' => hvw h'.symm]
  have term : ∀ w ∈ B, ((G.neighborFinset w).filter (· ∉ A ∪ B)).card <
      ((G.neighborFinset w).filter (· ∈ A)).card := by
    intro w hw
    have h1 : ((G.neighborFinset w).filter (· ∉ A ∪ B)).card ≤
        ((G.neighborFinset w).filter (· ∉ A)).card :=
      card_le_card fun x hx => by
        simp only [mem_filter, mem_union, not_or] at hx ⊢
        exact ⟨hx.1, hx.2.1⟩
    have h2 := card_filter_add_card_filter_not (s := G.neighborFinset w) (· ∈ A)
    rw [G.card_neighborFinset_eq_degree] at h2
    have h3 := h w hw
    omega
  rw [sum_union hAB, sum_congr rfl split, sum_add_distrib, dc]
  have := sum_lt_sum_of_nonempty hB term
  omega

-- When no vertex of an infinite graph is isolated and `q > 1/2`, no finite set is contagious under
-- progressive updates.
theorem not_isContagious [Infinite V] (hiso : ∀ v, ¬G.IsIsolated v) {q : ℝ} (hq : 1 / 2 < q)
    (S : Finset V) : ¬IsContagious G q (S : Set V) := by
  classical
  have hq0 : 0 < q := by linarith
  have hdeg : ∀ v, 0 < G.degree v := fun v => (G.degree_pos v).mpr (hiso v)
  have hfin := adoptersAfter_finite G hiso hq0 S.finite_toSet
  have hmem : ∀ n x, x ∈ (hfin n).toFinset ↔ x ∈ adoptersAfter G q (S : Set V) n :=
    fun n x => Set.Finite.mem_toFinset _
  -- the number of edges leaving the adopters after `n` steps
  let b : ℕ → ℕ := fun n =>
    ∑ v ∈ (hfin n).toFinset, ((G.neighborFinset v).filter (· ∉ (hfin n).toFinset)).card
  have hstep : ∀ n, adoptersAfter G q (S : Set V) (n + 1) ≠ adoptersAfter G q (S : Set V) n →
      b (n + 1) < b n := by
    intro n hne
    have hsub : (hfin n).toFinset ⊆ (hfin (n + 1)).toFinset := fun x hx => by
      rw [hmem] at hx ⊢
      exact Or.inl hx
    have hunion : (hfin n).toFinset ∪ ((hfin (n + 1)).toFinset \ (hfin n).toFinset) =
        (hfin (n + 1)).toFinset := union_sdiff_of_subset hsub
    have hB : ((hfin (n + 1)).toFinset \ (hfin n).toFinset).Nonempty := by
      rw [sdiff_nonempty]
      intro h
      apply hne
      ext x
      constructor
      · intro hx
        rw [← hmem] at hx ⊢
        exact h hx
      · intro hx
        exact Or.inl hx
    have hmaj : ∀ w ∈ (hfin (n + 1)).toFinset \ (hfin n).toFinset,
        G.degree w < 2 * ((G.neighborFinset w).filter (· ∈ (hfin n).toFinset)).card := by
      intro w hw
      rw [mem_sdiff, hmem, hmem] at hw
      have hbr : q * (G.degree w : ℝ) ≤ neighborAdopters G (adoptersAfter G q (S : Set V) n) w :=
        hw.1.resolve_left hw.2
      have heq : neighborAdopters G (adoptersAfter G q (S : Set V) n) w =
          ((G.neighborFinset w).filter (· ∈ (hfin n).toFinset)).card := by
        unfold neighborAdopters
        congr 1
        ext x
        simp only [mem_filter, hmem]
      rw [heq] at hbr
      have hd : (0 : ℝ) < G.degree w := by exact_mod_cast hdeg w
      have : (G.degree w : ℝ) < 2 * ((G.neighborFinset w).filter (· ∈ (hfin n).toFinset)).card := by
        nlinarith [mul_pos (sub_pos.mpr hq) hd]
      exact_mod_cast this
    have hlt := sum_card_filter_notMem_union_lt G disjoint_sdiff hB hmaj
    rw [hunion] at hlt
    exact hlt
  -- the adopters stop growing
  obtain ⟨N, hN⟩ :
      ∃ N, adoptersAfter G q (S : Set V) (N + 1) = adoptersAfter G q (S : Set V) N := by
    by_contra hne
    simp only [not_exists] at hne
    have hdec : ∀ n, b n + n ≤ b 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := hstep n (hne n)
        omega
    have := hdec (b 0 + 1)
    omega
  have hstable : ∀ k, adoptersAfter G q (S : Set V) (N + k) = adoptersAfter G q (S : Set V) N := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change progressiveStep G q (adoptersAfter G q (S : Set V) (N + k)) = _
      rw [ih]
      exact hN
  intro hc
  obtain ⟨v, hv⟩ := (hfin N).exists_notMem
  obtain ⟨n, hn⟩ := hc v
  have hvn := hn (N + n) (by omega)
  rw [hstable] at hvn
  exact hv hvn

/-- **Morris's 1/2 bound on the contagion threshold.** If $G$ is an infinite locally finite graph
without isolated vertices, then for every $q > 1/2$ no finite set is contagious under either
dynamics. Hence the contagion threshold of every such graph is at most $1/2$.

Here each vertex chooses between an old and a new behavior, and adopting the new one is a best
response at a vertex $v$ exactly when $q \deg(v)$ is at most the number of neighbors of $v$ that
have adopted it. Under the best-response dynamics every vertex updates to its best response in
each round; under the progressive dynamics adopters also keep the new behavior. A set of initial
adopters is contagious when every vertex eventually adopts the new behavior permanently, and the
contagion threshold is the supremum of the $q \in [0, 1]$ for which some finite set is contagious
under the progressive dynamics.

Source's version: the source defines the contagion threshold with the best-response dynamics. Its
proof of Theorem 2.2 shows that for $q > 1/2$ no finite set is contagious under the progressive
dynamics, as the number of edges leaving the adopters drops at every step at which the adopters
grow, and carries the bound to the best-response dynamics through its Theorem 2.1. The proof takes
the adopters to stay finite, which uses that no node is isolated.

Source: derived here, for Theorem 2.2 of Jon Kleinberg, "Cascading Behavior in Networks: Algorithmic
and Economic Issues", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.),
*Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 24, pp. 613–632 (not read);
numbering of the author's version posted on J. Kleinberg's page at Cornell University (the version
read): §2, Theorems 2.1 and 2.2, which is stated there for countably infinite, locally finite graphs
and $0 < q < 1$, with the threshold defined by the best-response dynamics and no hypothesis on
isolated nodes.

Source: Stephen Morris, "Contagion", *Review of Economic Studies* 67(1) (2000), 57–78 (not read),
to which Kleinberg's chapter credits its Theorems 2.1 and 2.2. -/
theorem contagionThreshold_le_half [Infinite V] (hiso : ∀ v, ¬G.IsIsolated v) :
    (∀ q : ℝ, 1 / 2 < q → ∀ S : Finset V,
      ¬IsContagious G q (S : Set V) ∧ ¬IsBestResponseContagious G q (S : Set V)) ∧
    contagionThreshold G ≤ 1 / 2 := by
  refine ⟨fun q hq S => ⟨not_isContagious G hiso hq S,
    fun h => not_isContagious G hiso hq S h.isContagious⟩, ?_⟩
  unfold contagionThreshold
  refine Real.sSup_le (fun q hq => ?_) (by norm_num)
  obtain ⟨-, S, hS⟩ := hq
  by_contra h
  exact not_isContagious G hiso (lt_of_not_ge h) S hS

end MathlibExt.GameTheory.NetworkCoordination
