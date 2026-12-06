/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.OrderIsoNat

/-!
# H-index iteration converges to coreness

For a finite family of reals $(x_j)_{j \in s}$, the H-operator $\mathcal H(x_j : j \in s)$ is the
largest natural number $y$ such that at least $y$ of the $x_j$ are at least $y$
(`Finset.hIndex`); it is $0$ for the empty family. On a simple graph $G$ with finitely many
vertices, the $n$-order H-index (`SimpleGraph.iteratedHIndex`) starts from the degrees,
$h^{(0)}_i = k_i$, and applies the H-operator to the neighbours' values,
$h^{(n+1)}_i = \mathcal H(h^{(n)}_j : j \in N(i))$. The $k$-core of $G$ (`SimpleGraph.kCore`) is the
largest vertex set inducing a subgraph of minimum degree at least $k$, the coreness $c_i$
(`SimpleGraph.coreness`) is the largest $k$ whose $k$-core contains $i$, and the shell index
(`SimpleGraph.shellIndex`) is the least $k$ such that repeatedly deleting the vertices of degree at
most $k$ deletes $i$.

The main theorem, `SimpleGraph.iteratedHIndex_antitone_eventually_eq_coreness`, states that for
every vertex $i$ of a simple graph on a finite vertex type, the sequence
$h^{(0)}_i, h^{(1)}_i, \dots$ is nonincreasing and eventually constant, equal to $c_i$, and that
$c_i$ is the shell index of $i$. For an isolated vertex all these numbers are $0$.

The proof follows the source: every $h^{(n)}_i$ is at least $c_i$, since on the $c_i$-core all
indices are at least $c_i$; and once the iteration is constant, the vertices $j$ with
$h^{(n)}_j \ge h^{(n)}_i$ induce a subgraph of minimum degree at least $h^{(n)}_i$.

## References

* L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, *The H-index of a network node and its relation
  to degree and coreness*, Nature Communications 7 (2016) 10168: the operator $\mathcal H$,
  equation (2) and Theorem 1, with its proof in Methods.
-/

@[expose] public section

open Finset

namespace Finset

variable {ι : Type*} {s t : Finset ι} {x x' : ι → ℝ} {y : ℕ}

/-- **H-operator.** For a finite family of reals $(x_j)_{j \in s}$ indexed by a finset $s$, such
as a list $(x_1, \dots, x_m)$ indexed by $\{1, \dots, m\}$, $\mathcal H(x_j : j \in s)$ is the
largest natural number $y \le |s|$ such that at least $y$ indices $j \in s$ satisfy $x_j \ge y$.

Source: L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, Nature Communications 7 (2016) 10168,
the operator $\mathcal H$. -/
noncomputable def hIndex (s : Finset ι) (x : ι → ℝ) : ℕ :=
  Nat.findGreatest (fun y : ℕ => y ≤ #{j ∈ s | (y : ℝ) ≤ x j}) #s

-- A natural number `y` is at most `𝓗` exactly when at least `y` of the values are at least `y`;
-- so `𝓗` is the largest such `y`, with no bound needed.
theorem le_hIndex_iff : y ≤ s.hIndex x ↔ y ≤ #{j ∈ s | (y : ℝ) ≤ x j} := by
  constructor
  · intro hy
    have hspec : s.hIndex x ≤ #{j ∈ s | ((s.hIndex x : ℕ) : ℝ) ≤ x j} :=
      Nat.findGreatest_spec (P := fun y : ℕ => y ≤ #{j ∈ s | (y : ℝ) ≤ x j}) (Nat.zero_le _)
        (Nat.zero_le _)
    refine (hy.trans hspec).trans (card_le_card fun j hj => ?_)
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, le_trans (by exact_mod_cast hy) hj.2⟩
  · intro hy
    exact Nat.le_findGreatest (hy.trans (card_filter_le _ _)) hy

-- `𝓗 = y` exactly when at least `y` values are at least `y` but not `y + 1` at least `y + 1`.
theorem hIndex_eq_iff : s.hIndex x = y ↔
    y ≤ #{j ∈ s | (y : ℝ) ≤ x j} ∧ #{j ∈ s | ((y + 1 : ℕ) : ℝ) ≤ x j} < y + 1 := by
  rw [← le_hIndex_iff, ← not_le, ← le_hIndex_iff]
  omega

theorem hIndex_le_card : s.hIndex x ≤ #s :=
  Nat.findGreatest_le _

@[simp]
theorem hIndex_empty : (∅ : Finset ι).hIndex x = 0 :=
  Nat.le_zero.1 hIndex_le_card

-- On natural-number values, `𝓗` is computed with natural-number comparisons.
theorem hIndex_natCast (s : Finset ι) (f : ι → ℕ) :
    s.hIndex (fun j => (f j : ℝ)) = Nat.findGreatest (fun y : ℕ => y ≤ #{j ∈ s | y ≤ f j}) #s := by
  simp only [hIndex, Nat.cast_le]

-- `𝓗` is monotone in the values.
theorem hIndex_mono (h : ∀ j ∈ s, x j ≤ x' j) : s.hIndex x ≤ s.hIndex x' := by
  rw [le_hIndex_iff]
  refine (le_hIndex_iff.1 le_rfl).trans (card_le_card fun j hj => ?_)
  rw [mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.trans (h j hj.1)⟩

-- If `y` values indexed by `t ⊆ s` are at least `y`, then `y ≤ 𝓗`.
theorem le_hIndex_of_subset (hts : t ⊆ s) (hy : y ≤ #t) (hx : ∀ j ∈ t, (y : ℝ) ≤ x j) :
    y ≤ s.hIndex x :=
  le_hIndex_iff.2 <| hy.trans <| card_le_card fun j hj => mem_filter.2 ⟨hts hj, hx j hj⟩

end Finset

namespace SimpleGraph

/-! ### Cores, coreness and shell index -/

section Core

/-- **k-core of a graph.** For a simple graph $G$ on a finite vertex type $V$ and $k \in \mathbb N$,
the $k$-core of $G$ is the union of all vertex sets $S \subseteq V$ in which every vertex has at
least $k$ neighbours in $S$, that is, degree at least $k$ in the induced subgraph $G[S]$.

Source: L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, Nature Communications 7 (2016) 10168,
the $k$-core decomposition. -/
def kCore {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) : Set V :=
  ⋃₀ {S : Set V | ∀ v ∈ S, k ≤ (G.neighborSet v ∩ S).ncard}

/-- **Coreness of a graph vertex.** For a simple graph $G$ on a finite vertex type, the coreness
of a vertex $i$ is the supremum in $\mathbb N$ of the natural numbers $k$ such that $i$ lies in
the $k$-core of $G$ (in $\mathbb N$, a set with no upper bound has supremum $0$).

Source: L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, Nature Communications 7 (2016) 10168,
the $k$-core decomposition. -/
noncomputable def coreness {V : Type*} [Finite V] (G : SimpleGraph V) (i : V) : ℕ :=
  sSup {k | i ∈ G.kCore k}

/-- **Shell index of a graph vertex.** For a simple graph $G$ on a finite vertex type and
$k \in \mathbb N$, a pruning round at level $k$ deletes from a vertex set $S$ every vertex with at
most $k$ neighbours in $S$. The shell index of a vertex $i$ is the least $k$ such that
successive pruning rounds at level $k$, started from the whole vertex set, delete $i$ after
finitely many rounds ($0$ if there is no such $k$). The levels run over all $k \in \mathbb N$,
starting at $k = 0$.

Source: L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, Nature Communications 7 (2016) 10168,
the $k$-core decomposition into shells. -/
noncomputable def shellIndex {V : Type*} [Finite V] (G : SimpleGraph V) (i : V) : ℕ :=
  sInf {k | ∃ n, i ∉ (fun S : Set V => {v ∈ S | k < (G.neighborSet v ∩ S).ncard})^[n] Set.univ}

variable {V : Type*} [Finite V] {G : SimpleGraph V}

theorem mem_kCore {k : ℕ} {v : V} :
    v ∈ G.kCore k ↔ ∃ S : Set V, (∀ w ∈ S, k ≤ (G.neighborSet w ∩ S).ncard) ∧ v ∈ S := by
  simp [kCore]

-- Every vertex set inducing minimum degree at least `k` lies in the `k`-core.
theorem subset_kCore {S : Set V} {k : ℕ} (hS : ∀ w ∈ S, k ≤ (G.neighborSet w ∩ S).ncard) :
    S ⊆ G.kCore k :=
  Set.subset_sUnion_of_mem hS

-- The `k`-core itself induces minimum degree at least `k`, so it is the largest such set.
theorem le_ncard_neighborSet_inter_kCore {k : ℕ} {v : V} (hv : v ∈ G.kCore k) :
    k ≤ (G.neighborSet v ∩ G.kCore k).ncard := by
  obtain ⟨S, hS, hvS⟩ := mem_kCore.1 hv
  exact (hS v hvS).trans (Set.ncard_le_ncard (Set.inter_subset_inter_right _ (subset_kCore hS)))

variable (G) in
theorem kCore_anti : Antitone G.kCore :=
  fun _ _ hkl => Set.sUnion_subset_sUnion fun _ hS w hw => hkl.trans (hS w hw)

variable (G) in
@[simp]
theorem kCore_zero : G.kCore 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ => subset_kCore (S := Set.univ) (fun _ _ => Nat.zero_le _) trivial

theorem le_card_of_mem_kCore {k : ℕ} {v : V} (hv : v ∈ G.kCore k) : k ≤ Nat.card V :=
  (le_ncard_neighborSet_inter_kCore hv).trans <|
    (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (Set.ncard_univ V)

variable (G) in
theorem bddAbove_setOf_mem_kCore (i : V) : BddAbove {k | i ∈ G.kCore k} :=
  ⟨Nat.card V, fun _ hk => le_card_of_mem_kCore hk⟩

-- The coreness is the largest `k` whose `k`-core contains `i`.
theorem le_coreness_iff {k : ℕ} {i : V} : k ≤ G.coreness i ↔ i ∈ G.kCore k := by
  refine ⟨fun hk => G.kCore_anti hk ?_, fun hk => le_csSup (G.bddAbove_setOf_mem_kCore i) hk⟩
  exact Nat.sSup_mem ⟨0, by simp⟩ (G.bddAbove_setOf_mem_kCore i)

variable (G) in
theorem mem_kCore_coreness (i : V) : i ∈ G.kCore (G.coreness i) :=
  le_coreness_iff.1 le_rfl

-- One pruning round at level `k`.
private def prune (G : SimpleGraph V) (k : ℕ) (S : Set V) : Set V :=
  {v ∈ S | k < (G.neighborSet v ∩ S).ncard}

omit [Finite V] in
private theorem prune_subset (k : ℕ) (S : Set V) : G.prune k S ⊆ S :=
  fun _ hv => hv.1

private theorem kCore_succ_subset_prune_iterate (k n : ℕ) :
    G.kCore (k + 1) ⊆ (G.prune k)^[n] Set.univ := by
  induction n with
  | zero => exact Set.subset_univ _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro v hv
    exact ⟨ih hv, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) <|
      (le_ncard_neighborSet_inter_kCore hv).trans
        (Set.ncard_le_ncard (Set.inter_subset_inter_right _ ih))⟩

private theorem exists_prune_iterate_fixed (k : ℕ) :
    ∃ N, G.prune k ((G.prune k)^[N] Set.univ) = (G.prune k)^[N] Set.univ := by
  have hsub (n : ℕ) : (G.prune k)^[n + 1] Set.univ ⊆ (G.prune k)^[n] Set.univ := by
    rw [Function.iterate_succ_apply']
    exact prune_subset k _
  obtain ⟨N, hN⟩ := WellFoundedLT.antitone_chain_condition
    (antitone_nat_of_succ_le (f := fun n => (G.prune k)^[n] Set.univ) hsub)
  refine ⟨N, ?_⟩
  rw [← Function.iterate_succ_apply' (G.prune k)]
  exact (hN (N + 1) (Nat.le_succ N)).symm

-- A vertex survives every pruning round at level `k` exactly when it lies in the `(k + 1)`-core.
private theorem forall_mem_prune_iterate_iff (k : ℕ) (i : V) :
    (∀ n, i ∈ (G.prune k)^[n] Set.univ) ↔ i ∈ G.kCore (k + 1) := by
  refine ⟨fun hi => ?_, fun hi n => kCore_succ_subset_prune_iterate k n hi⟩
  obtain ⟨N, hN⟩ := exists_prune_iterate_fixed (G := G) k
  refine subset_kCore (fun w hw => ?_) (hi N)
  rw [← hN] at hw
  exact Nat.succ_le_of_lt (hN ▸ hw.2)

variable (G) in
theorem coreness_eq_shellIndex (i : V) : G.coreness i = G.shellIndex i := by
  have hset : {k | ∃ n, i ∉ (fun S : Set V => {v ∈ S | k < (G.neighborSet v ∩ S).ncard})^[n]
      Set.univ} = Set.Ici (G.coreness i) := by
    ext k
    change (∃ n, i ∉ (G.prune k)^[n] Set.univ) ↔ G.coreness i ≤ k
    rw [← not_iff_not, not_exists]
    simp only [not_not, not_le]
    rw [forall_mem_prune_iterate_iff, ← le_coreness_iff, Nat.succ_le_iff]
  rw [shellIndex, hset, csInf_Ici]

end Core

/-! ### The n-order H-index -/

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **n-order H-index of a graph vertex.** For a simple graph $G$ on a finite vertex type, the
$n$-order H-index $h^{(n)}_i$ of a vertex $i$ is given by $h^{(0)}_i = k_i$, the degree of $i$,
and $h^{(n+1)}_i = \mathcal H(h^{(n)}_j : j \in N(i))$, the H-operator `Finset.hIndex` applied to
the $n$-order H-indices of the neighbours of $i$. The first-order index $h^{(1)}_i$ is the H-index
of $i$.

Source: L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, Nature Communications 7 (2016) 10168,
equation (2). -/
noncomputable def iteratedHIndex : ℕ → V → ℕ
  | 0, i => G.degree i
  | n + 1, i => (G.neighborFinset i).hIndex fun j => (iteratedHIndex n j : ℝ)

@[simp]
theorem iteratedHIndex_zero (i : V) : G.iteratedHIndex 0 i = G.degree i :=
  rfl

theorem iteratedHIndex_succ (n : ℕ) (i : V) :
    G.iteratedHIndex (n + 1) i = (G.neighborFinset i).hIndex fun j => (G.iteratedHIndex n j : ℝ) :=
  rfl

theorem iteratedHIndex_succ_le (n : ℕ) (i : V) :
    G.iteratedHIndex (n + 1) i ≤ G.iteratedHIndex n i := by
  induction n generalizing i with
  | zero => exact hIndex_le_card
  | succ n ih => exact hIndex_mono fun j _ => by exact_mod_cast ih j

theorem antitone_iteratedHIndex (i : V) : Antitone (G.iteratedHIndex · i) :=
  antitone_nat_of_succ_le fun n => G.iteratedHIndex_succ_le n i

variable {G}

-- The H-index `h⁽¹⁾ᵢ` is the largest `h` such that `i` has at least `h` neighbours of degree at
-- least `h`.
theorem le_iteratedHIndex_one_iff {h : ℕ} {i : V} :
    h ≤ G.iteratedHIndex 1 i ↔ h ≤ #{j ∈ G.neighborFinset i | h ≤ G.degree j} := by
  rw [iteratedHIndex_succ, le_hIndex_iff]
  simp only [iteratedHIndex_zero, Nat.cast_le]

theorem le_degree_of_mem_kCore {k : ℕ} {v : V} (hv : v ∈ G.kCore k) : k ≤ G.degree v :=
  (le_ncard_neighborSet_inter_kCore hv).trans
    ((Set.ncard_le_ncard Set.inter_subset_left).trans_eq (G.ncard_neighborSet v))

-- Every index of a vertex of the `k`-core is at least `k`.
theorem le_iteratedHIndex_of_mem_kCore {k : ℕ} (n : ℕ) {i : V} (hi : i ∈ G.kCore k) :
    k ≤ G.iteratedHIndex n i := by
  classical
  induction n generalizing i with
  | zero => exact le_degree_of_mem_kCore hi
  | succ n ih =>
    refine le_hIndex_of_subset (t := {j ∈ G.neighborFinset i | j ∈ G.kCore k})
      (filter_subset _ _) ?_ fun j hj => by exact_mod_cast ih (mem_filter.1 hj).2
    refine (le_ncard_neighborSet_inter_kCore hi).trans_eq ?_
    rw [← Set.ncard_coe_finset, coe_filter, ← Set.sep_mem_eq]
    simp [mem_neighborFinset]

variable (G) in
theorem coreness_le_iteratedHIndex (n : ℕ) (i : V) : G.coreness i ≤ G.iteratedHIndex n i :=
  le_iteratedHIndex_of_mem_kCore n (G.mem_kCore_coreness i)

-- Once the iteration is constant, its values are at most the corenesses.
theorem iteratedHIndex_le_coreness_of_succ_eq {N : ℕ}
    (hN : ∀ j, G.iteratedHIndex (N + 1) j = G.iteratedHIndex N j) (i : V) :
    G.iteratedHIndex N i ≤ G.coreness i := by
  classical
  rw [le_coreness_iff]
  refine subset_kCore (S := {j | G.iteratedHIndex N i ≤ G.iteratedHIndex N j})
    (fun j hj => ?_) (le_refl (G.iteratedHIndex N i))
  have hfix : G.iteratedHIndex N j ≤
      #{l ∈ G.neighborFinset j | ((G.iteratedHIndex N j : ℕ) : ℝ) ≤ G.iteratedHIndex N l} := by
    rw [← le_hIndex_iff, ← iteratedHIndex_succ, hN j]
  have hj' : G.iteratedHIndex N i ≤ G.iteratedHIndex N j := hj
  refine hj'.trans (hfix.trans ?_)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard fun l hl => ?_
  simp only [coe_filter, mem_neighborFinset, Nat.cast_le] at hl
  exact ⟨hl.1, hj'.trans hl.2⟩

variable (G) in
/-- **H-index iteration converges to coreness (Lü, Zhou, Zhang and Stanley).** Let $G$ be a
simple graph on a finite vertex type. The H-operator $\mathcal H$ (`Finset.hIndex`) sends a finite
family of reals to the largest natural number $y$ such that at least $y$ members of the family are
at least $y$. The $n$-order H-indices of the vertices are given by $h^{(0)}_i$, the degree of $i$,
and $h^{(n+1)}_i = \mathcal H(h^{(n)}_j : j \in N(i))$, where $N(i)$ is the set of neighbours of
$i$. For every vertex $i$, the sequence $h^{(0)}_i, h^{(1)}_i, h^{(2)}_i, \dots$ is nonincreasing
and eventually constant, equal to the coreness $c_i$ of $i$: the largest $k$ such that $i$ lies in
the $k$-core of $G$, the largest vertex set in which every vertex has at least $k$ neighbours in
that set. Moreover $c_i$ is the shell index of $i$: the least $k \ge 0$ such that repeatedly
deleting, from the whole vertex set, the vertices with at most $k$ neighbours among those remaining
deletes $i$.

Source: L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, Nature Communications 7 (2016) 10168,
Theorem 1. -/
theorem iteratedHIndex_antitone_eventually_eq_coreness (i : V) :
    Antitone (G.iteratedHIndex · i) ∧
      (∃ N, ∀ n ≥ N, G.iteratedHIndex n i = G.coreness i) ∧ G.coreness i = G.shellIndex i := by
  refine ⟨G.antitone_iteratedHIndex i, ?_, G.coreness_eq_shellIndex i⟩
  choose M hM using fun j => WellFoundedLT.antitone_chain_condition (G.antitone_iteratedHIndex j)
  have hstable (n : ℕ) (hn : univ.sup M ≤ n) (j : V) :
      G.iteratedHIndex n j = G.iteratedHIndex (univ.sup M) j := by
    have hj : M j ≤ univ.sup M := le_sup (mem_univ j)
    rw [← hM j n (hj.trans hn), ← hM j _ hj]
  refine ⟨univ.sup M, fun n hn => ?_⟩
  rw [hstable n hn i]
  exact le_antisymm
    (iteratedHIndex_le_coreness_of_succ_eq (fun j => hstable _ (Nat.le_succ _) j) i)
    (G.coreness_le_iteratedHIndex _ i)

end SimpleGraph

end
