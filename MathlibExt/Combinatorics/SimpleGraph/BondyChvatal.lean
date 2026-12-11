/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Ore
public import Mathlib.Logic.Relation
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Degree-sum closure and Hamilton cycles

A legal step adds one missing edge using the degrees *in the current graph*. Every terminal
sequence of such steps gives the same least closed supergraph. The single-edge lemma extracted
from the proof of Ore's theorem transfers Hamiltonicity back along the sequence.
-/

namespace SimpleGraph

open Finset Relation

variable {V : Type*} [Fintype V]

/-- **Bondy–Chvátal closure step.** On a finite vertex set of size $n$, go from $G$ to $H$ by
adding exactly one missing edge between distinct vertices whose degrees in $G$ sum to at least
$n$.

Source: L. Stacho and D. Szeszlér, *On a generalization of Chvátal's condition giving new
hamiltonian degree sequences*, [§1, definition before Theorem 2, p. 2](https://www.sfu.ca/~lstacho/Ladislav_Stachos_site/Publications_files/chvatal05.pdf#page=2),
following J. A. Bondy and V. Chvátal. -/
@[expose] public def BondyChvatalStep (G H : SimpleGraph V) : Prop :=
  ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ Fintype.card V ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard ∧
    H = G ⊔ edge u v

/-- **Bondy–Chvátal closure.** The closure of a finite $n$-vertex graph is the least supergraph
in which any two distinct vertices whose degrees sum to at least $n$ are adjacent.

Source: L. Stacho and D. Szeszlér, *On a generalization of Chvátal's condition giving new
hamiltonian degree sequences*, [§1, definition before Theorem 2, p. 2](https://www.sfu.ca/~lstacho/Ladislav_Stachos_site/Publications_files/chvatal05.pdf#page=2).
Their iterative construction agrees with this least supergraph. -/
public noncomputable def bondyChvatalClosure (G : SimpleGraph V) : SimpleGraph V :=
  sInf {H | G ≤ H ∧ ∀ K, ¬ BondyChvatalStep H K}

private lemma step_lt {G H : SimpleGraph V} (s : BondyChvatalStep G H) : G < H := by
  obtain ⟨u, v, ne, non, _, rfl⟩ := s
  exact G.lt_sup_edge u v ne non

private lemma reaches_le {G H : SimpleGraph V} (p : ReflTransGen BondyChvatalStep G H) : G ≤ H := by
  induction p with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (step_lt h).le

private lemma closed_contains {G H T : SimpleGraph V} (p : ReflTransGen BondyChvatalStep G H)
    (inc : G ≤ T) (closed : ∀ K, ¬ BondyChvatalStep T K) : H ≤ T := by
  induction p with
  | refl => exact inc
  | tail _ h ih =>
    obtain ⟨u, v, ne, non, deg, rfl⟩ := h
    apply sup_le ih; apply (edge_le_iff T).mpr; right
    by_contra miss
    have mon (w : V) := Set.ncard_le_ncard (neighborSet_mono ih w)
    exact closed _ ⟨u, v, ne, miss, deg.trans (Nat.add_le_add (mon u) (mon v)), rfl⟩

private lemma terminal_eq {G H : SimpleGraph V} (p : ReflTransGen BondyChvatalStep G H)
    (endp : ∀ K, ¬ BondyChvatalStep H K) : H = G.bondyChvatalClosure := by
  exact le_antisymm (le_sInf fun _ ht => closed_contains p ht.1 ht.2)
    (sInf_le ⟨reaches_le p, endp⟩)

/-- **Order independence of the degree-sum closure.** Some finite sequence of legal edge
additions reaches the closure. For every such sequence from $G$ to $H$, no legal edge remains
at $H$ if and only if $H$ is the closure of $G$.

Source: J. A. Bondy and V. Chvátal's closure as described in L. Stacho and D. Szeszlér,
*On a generalization of Chvátal's condition giving new hamiltonian degree sequences*,
[§1, before Theorem 2, p. 2](https://www.sfu.ca/~lstacho/Ladislav_Stachos_site/Publications_files/chvatal05.pdf#page=2).
The least-supergraph characterization is proved here. -/
public theorem bondyChvatalClosure_terminal (G : SimpleGraph V) :
    ReflTransGen BondyChvatalStep G G.bondyChvatalClosure ∧
      ∀ H, ReflTransGen BondyChvatalStep G H →
        ((∀ K, ¬ BondyChvatalStep H K) ↔ H = G.bondyChvatalClosure) := by
  classical
  let S := univ.filter (ReflTransGen BondyChvatalStep G)
  obtain ⟨M, hm, best⟩ := exists_max_image S (fun H => H.edgeSet.ncard)
    ⟨G, mem_filter.mpr ⟨mem_univ _, .refl⟩⟩
  have path := (mem_filter.mp hm).2
  have stop (K) (h : BondyChvatalStep M K) : False := by
    have lt := Set.ncard_lt_ncard (edgeSet_strict_mono (step_lt h))
    exact (not_lt_of_ge (best K (mem_filter.mpr ⟨mem_univ _, path.tail h⟩))) lt
  obtain rfl := (terminal_eq path stop).symm
  exact ⟨path, fun H p => ⟨terminal_eq p, fun eq => eq ▸ stop⟩⟩

/-- **Least closed supergraph in degree-sum closure.** Among all supergraphs of a finite graph
$G$ admitting no further Bondy–Chvátal step, the closure of $G$ is the least under edge inclusion.

Source: L. Stacho and D. Szeszlér, *On a generalization of Chvátal's condition giving new
hamiltonian degree sequences*, [§1, before Theorem 2, p. 2](https://www.sfu.ca/~lstacho/Ladislav_Stachos_site/Publications_files/chvatal05.pdf#page=2),
for the iterative closure. The least-element formulation is derived here. -/
public theorem bondyChvatalClosure_isLeast (G : SimpleGraph V) :
    IsLeast {H | G ≤ H ∧ ∀ K, ¬ BondyChvatalStep H K} G.bondyChvatalClosure := by
  obtain ⟨p, terminal⟩ := bondyChvatalClosure_terminal G
  exact ⟨⟨reaches_le p, (terminal _ p).mpr rfl⟩, fun _ h => closed_contains p h.1 h.2⟩

open Classical in
/-- **Bondy–Chvátal closure theorem.** A finite simple graph on at least three vertices has a
Hamilton cycle if and only if its degree-sum closure has a Hamilton cycle.

Source: J. A. Bondy and V. Chvátal, as stated in L. Stacho and D. Szeszlér, *On a generalization
of Chvátal's condition giving new hamiltonian degree sequences*,
[Theorem 2, p. 2](https://www.sfu.ca/~lstacho/Ladislav_Stachos_site/Publications_files/chvatal05.pdf#page=2). -/
public theorem isHamiltonian_iff_bondyChvatalClosure {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (hn : 3 ≤ Fintype.card W) :
    G.IsHamiltonian ↔ G.bondyChvatalClosure.IsHamiltonian := by
  classical
  have go {H : SimpleGraph W} (p : ReflTransGen BondyChvatalStep G H) :
      G.IsHamiltonian ↔ H.IsHamiltonian := by
    induction p with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨u, v, ne, _, deg, rfl⟩ := h
      simp only [ncard_neighborSet] at deg
      exact ih.trans (isHamiltonian_sup_edge_iff_of_degree_sum _ hn ne deg).symm
  exact go (bondyChvatalClosure_terminal G).1

private lemma low_degree_index {n k t : ℕ} (d : Fin n → ℕ) (sorted : Monotone d)
    (pos : 0 < k) (le : k ≤ n) (S : Finset (Fin n)) (many : k ≤ S.card)
    (low : ∀ v ∈ S, d v ≤ t) : d ⟨k - 1, by omega⟩ ≤ t := by
  apply (Tuple.lt_card_le_iff_apply_le_of_monotone sorted).mp
  have sub : S ⊆ univ.filter (fun i => d i ≤ t) :=
    fun i hi => mem_filter.mpr ⟨mem_univ i, low i hi⟩
  exact lt_of_lt_of_le (by change k - 1 < S.card; omega) (card_le_card sub)

-- Choose a nonedge of maximum degree sum, with u the lower-degree endpoint. Low-degree
-- vertices in the two complementary neighborhoods then violate Chvátal's degree condition.
private lemma degree_obstruction {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (inc : G ≤ H)
    (sorted : Monotone (fun v => G.degree v))
    {u v : Fin n} (ne : u ≠ v) (miss : ¬ H.Adj u v) (ord : H.degree u ≤ H.degree v)
    (sumlt : H.degree u + H.degree v < n)
    (best : ∀ a b, a ≠ b → ¬ H.Adj a b → H.degree a + H.degree b ≤ H.degree u + H.degree v) :
    ∃ (k : ℕ) (pos : 0 < k) (half : 2 * k < n),
      G.degree ⟨k - 1, by omega⟩ ≤ k ∧ G.degree ⟨n - k - 1, by omega⟩ < n - k := by
  let k := max 1 (H.degree u)
  have pos : 0 < k := by dsimp [k]; omega
  have half : 2 * k < n := by dsimp [k]; omega
  refine ⟨k, pos, half, ?_, ?_⟩
  · let S := Hᶜ.neighborFinset v
    have mem : u ∈ S := (mem_neighborFinset _ _ _).mpr ⟨ne.symm, fun h => miss h.symm⟩
    have count : S.card = n - 1 - H.degree v := by
      rw [show S = Hᶜ.neighborFinset v from rfl, card_neighborFinset_eq_degree, degree_compl,
        Fintype.card_fin]
    apply low_degree_index (fun v => G.degree v) sorted pos (by omega) S
    · have := card_pos.mpr ⟨u, mem⟩; dsimp [k]; omega
    · intro w hw
      have adj : Hᶜ.Adj v w := (mem_neighborFinset _ _ _).mp hw
      have b := best v w adj.1 adj.2
      have le := degree_le_of_le (v := w) inc; dsimp [k]; omega
  · let S := insert u (Hᶜ.neighborFinset u)
    have du := H.degree_lt_card_verts u
    simp only [Fintype.card_fin] at du
    have count : S.card = n - H.degree u := by
      dsimp [S]; rw [card_insert_of_notMem (Hᶜ.notMem_neighborFinset_self _),
        card_neighborFinset_eq_degree, degree_compl, Fintype.card_fin]; omega
    have nv : 0 < (Hᶜ.neighborFinset v).card := card_pos.mpr
      ⟨u, (mem_neighborFinset _ _ _).mpr ⟨ne.symm, fun h => miss h.symm⟩⟩
    rw [card_neighborFinset_eq_degree, degree_compl, Fintype.card_fin] at nv
    have lt : H.degree v < n - k := by dsimp [k]; omega
    apply lt_of_le_of_lt _ lt
    apply low_degree_index (fun v => G.degree v) sorted (by omega : 0 < n - k) (by omega) S
    · dsimp [k]; omega
    · intro w hw
      have le := degree_le_of_le (v := w) inc
      rcases mem_insert.mp hw with rfl | h
      · exact le.trans ord
      · have adj : Hᶜ.Adj u w := (mem_neighborFinset _ _ _).mp h
        have := best u w adj.1 adj.2; omega

/-- **Chvátal's degree condition forces complete closure.** Let $G$ be a simple graph
on $n\ge3$ vertices. Label the vertices $1,\ldots,n$ in nondecreasing order of degree, and write
$d_k$ for the degree of vertex $k$. If $d_k\le k$ implies $d_{n-k}\ge n-k$ for every positive
integer $k<n/2$, then the Bondy–Chvátal closure is the complete graph.

Source: L. Stacho and D. Szeszlér, *On a generalization of Chvátal's condition giving new
hamiltonian degree sequences*, [§1, remark after Theorem 2, p. 2](https://www.sfu.ca/~lstacho/Ladislav_Stachos_site/Publications_files/chvatal05.pdf#page=2). -/
public theorem bondyChvatalClosure_eq_top_of_degree_sequence {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (sorted : Monotone (fun v => G.degree v))
    (cond : ∀ (k : ℕ) (_pos : 0 < k) (_half : 2 * k < n),
      G.degree ⟨k - 1, by omega⟩ ≤ k → n - k ≤ G.degree ⟨n - k - 1, by omega⟩) :
    G.bondyChvatalClosure = ⊤ := by
  classical
  let H := G.bondyChvatalClosure
  have cert := bondyChvatalClosure_terminal G
  have inc : G ≤ H := reaches_le cert.1
  have closed := (cert.2 H cert.1).mpr rfl
  let S := univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2
  by_contra incomplete
  have hS : S.Nonempty := by
    by_contra! empty
    apply incomplete; apply top_unique
    intro x y hxy; by_contra miss
    have mem : (x,y) ∈ S := mem_filter.mpr ⟨mem_univ _, hxy, miss⟩
    simp [empty] at mem
  obtain ⟨⟨u,v⟩, huv, maxp⟩ := exists_max_image S (fun p => H.degree p.1 + H.degree p.2) hS
  obtain ⟨ne, miss⟩ := (mem_filter.mp huv).2
  have best (a b : Fin n) (ne' : a ≠ b) (miss' : ¬ H.Adj a b) :=
    maxp (a,b) (mem_filter.mpr ⟨mem_univ _, ne', miss'⟩)
  have sumlt : H.degree u + H.degree v < n := by
    by_contra! ge; apply closed (H ⊔ edge u v)
    exact ⟨u, v, ne, miss, by simpa only [Fintype.card_fin, ncard_neighborSet] using ge, rfl⟩
  have impossible {a b : Fin n} (nab : a ≠ b) (mab : ¬ H.Adj a b) (ord : H.degree a ≤ H.degree b)
      (eq : H.degree a + H.degree b = H.degree u + H.degree v) : False := by
    obtain ⟨k, hk, hn', lo, hi⟩ := degree_obstruction hn G H inc sorted nab mab ord (eq ▸ sumlt)
      (fun i j ne' miss' => (best i j ne' miss').trans_eq eq.symm)
    exact hi.not_ge (cond k hk hn' lo)
  rcases le_total (H.degree u) (H.degree v) with h | h
  · exact impossible ne miss h rfl
  · exact impossible ne.symm (fun e => miss e.symm) h (Nat.add_comm ..)

/-- **Chvátal's degree-sequence Hamiltonicity theorem.** Let $G$ be a simple graph on
$n\ge3$ vertices. Label the vertices $1,\ldots,n$ in nondecreasing order of degree, and write
$d_k$ for the degree of vertex $k$. If $d_k\le k$ implies $d_{n-k}\ge n-k$ for every positive
integer $k<n/2$, then $G$ has a Hamilton cycle.

Source: V. Chvátal, as stated in L. Stacho and D. Szeszlér, *On a generalization of Chvátal's
condition giving new hamiltonian degree sequences*,
[Theorem 1, p. 2](https://www.sfu.ca/~lstacho/Ladislav_Stachos_site/Publications_files/chvatal05.pdf#page=2). -/
public theorem isHamiltonian_of_chvatal_degree_sequence {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (sorted : Monotone (fun v => G.degree v))
    (cond : ∀ (k : ℕ) (_pos : 0 < k) (_half : 2 * k < n),
      G.degree ⟨k - 1, by omega⟩ ≤ k → n - k ≤ G.degree ⟨n - k - 1, by omega⟩) :
    G.IsHamiltonian := by
  apply (isHamiltonian_iff_bondyChvatalClosure G (by simpa using hn)).mpr
  rw [bondyChvatalClosure_eq_top_of_degree_sequence hn G sorted cond]
  exact isHamiltonian_top (by simpa using hn)

end SimpleGraph
