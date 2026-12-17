/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.PerfectGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith

/-!
# Hammer–Simeone splittance

For a prescribed clique side the cheapest repair keeps all crossing pairs. Its cost plus the
degree sum of that side is the total edge count plus the number of pairs on the side. For a
fixed side size one should therefore use the largest degrees. Adding vertex `i` to the prefix
changes its cost by the zero-based index `i` minus its degree; take every nonpositive increment.
-/

namespace SimpleGraph

open Finset
open scoped symmDiff

variable {V : Type*}

/-- **Splittance of a finite graph.** This is the fewest edge additions and deletions needed
to obtain a graph on the same labelled vertices that admits a partition into a clique and an
independent set. Either side may be empty.

Source: P. L. Hammer and B. Simeone for splittance, and S. Foldes and P. L. Hammer for split
graphs, as stated in M. D. LaMar, *Split digraphs*,
[Definitions 1.1 and 1.4, pp. 1 and 3](https://arxiv.org/pdf/1005.2452v3#page=3). -/
@[expose] public noncomputable def splittance (G : SimpleGraph V) [Finite V] : ℕ := by
  classical
  let := Fintype.ofFinite V
  exact sInf {t : ℕ | ∃ (H : SimpleGraph V) (C : Set V), H.IsClique C ∧ H.IsIndepSet Cᶜ ∧
    (G.edgeFinset ∆ H.edgeFinset).card = t}

private def repair (G : SimpleGraph V) (C : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ C ∧ v ∈ C) ∨ (G.Adj u v ∧ (u ∈ C ∨ v ∈ C)))
  symm := ⟨fun u v h => by simpa [G.adj_comm v u, and_comm, or_comm, ne_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma repair_split (G : SimpleGraph V) (C : Finset V) :
    (repair G C).IsClique (C : Set V) ∧ (repair G C).IsIndepSet (C : Set V)ᶜ := by
  refine ⟨fun _ hu _ hv ne => ⟨ne, Or.inl ⟨hu, hv⟩⟩, ?_⟩
  intro u hu v hv _ h
  rcases h.2 with h | ⟨_, h | h⟩
  · exact hu h.1
  · exact hu h
  · exact hv h

private noncomputable def changes (G H : SimpleGraph V) := (G.edgeSet ∆ H.edgeSet).ncard

private lemma changes_finset [Fintype V] (G H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableEq V] : changes G H = (G.edgeFinset ∆ H.edgeFinset).card := by
  classical
  simp only [changes, ← Set.ncard_coe_finset (G.edgeFinset ∆ H.edgeFinset), coe_symmDiff,
    coe_edgeFinset]

private lemma splittance_as_inf [Finite V] (G : SimpleGraph V) :
    G.splittance = sInf {t : ℕ | ∃ (H : SimpleGraph V) (C : Set V),
      H.IsClique C ∧ H.IsIndepSet Cᶜ ∧ changes G H = t} := by
  classical
  unfold splittance
  apply congrArg (sInf : Set ℕ → ℕ); ext t
  simp only [Set.mem_ofPred_eq, changes, ← Set.ncard_coe_finset (_ ∆ _), coe_symmDiff,
    coe_edgeFinset]

private lemma repair_best [Finite V] {G H : SimpleGraph V} (C : Finset V)
    (hc : H.IsClique C) (hi : H.IsIndepSet (C : Set V)ᶜ) :
    changes G (repair G C) ≤ changes G H := by
  classical
  let := Fintype.ofFinite V
  rw [changes_finset, changes_finset]; apply card_le_card
  intro e; induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_symmDiff, mem_edgeFinset, mem_edgeSet]
    by_cases h : u = v
    · subst v; simp
    have key : (repair G C).Adj u v ↔ (u ∈ C ∧ v ∈ C) ∨ (G.Adj u v ∧ (u ∈ C ∨ v ∈ C)) :=
      and_iff_right h
    have hcc (hu : u ∈ C) (hv : v ∈ C) := hc hu hv h
    have hii (hu : u ∉ C) (hv : v ∉ C) := hi hu hv h
    rw [key]; tauto

private lemma cost [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    changes G (repair G S) + ∑ v ∈ S, G.degree v = S.card.choose 2 + G.edgeFinset.card := by
  classical
  let E := (⊤ : SimpleGraph V).edgeFinset
  let H := repair G S
  have count (F : Finset (Sym2 V)) (hf : F ⊆ E) : F.card = ∑ e ∈ E, if e ∈ F then 1 else 0 := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hf]; rfl
  have edges (J : SimpleGraph V) [DecidableRel J.Adj] : J.edgeFinset ⊆ E := edgeFinset_mono le_top
  have deg (v : V) : G.degree v = ∑ e ∈ E, if e ∈ G.edgeFinset ∧ v ∈ e then 1 else 0 := by
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter,
      count _ ((filter_subset ..).trans (edges G))]; simp
  let P := E.filter fun e => e.toFinset ⊆ S
  have pc : P.card = S.card.choose 2 := by
    rw [show P = (⊤ : SimpleGraph V).edgeFinset.filter (fun e => e.toFinset ⊆ S) from rfl,
      card_filter_edgeFinset_toFinset_subset]
    have eq := congrArg (fun F : SimpleGraph (S : Set V) => Nat.card F.edgeSet)
      (induce_top (S : Set V))
    simp only [Nat.card_eq_fintype_card, ← edgeFinset_card] at eq
    rw [eq, card_edgeFinset_top_eq_card_choose_two, ← Set.toFinset_card, toFinset_coe]
  have ds : G.edgeFinset ∆ H.edgeFinset ⊆ E :=
    Finset.symmDiff_subset_union.trans (union_subset (edges G) (edges H))
  rw [changes_finset, count _ ds, ← pc,
    count _ (show P ⊆ E from filter_subset ..), count _ (edges G)]
  simp_rw [deg]; rw [sum_comm (s := S), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    have ne : x ≠ y := mem_edgeFinset.mp he
    have term : (∑ v ∈ S, if s(x,y) ∈ G.edgeFinset ∧ v ∈ s(x,y) then 1 else 0) =
        if G.Adj x y then (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) else 0 := by
      by_cases g : G.Adj x y
      · have exp (v) : (if s(x,y) ∈ G.edgeFinset ∧ v ∈ s(x,y) then 1 else 0 : ℕ) =
            (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
          by_cases h : v = x <;> by_cases h' : v = y <;> simp_all
        simp_rw [exp]; simp [sum_add_distrib, g]
      · simp [g]
    rw [term]
    have pair : s(x,y) ∈ P ↔ x ∈ S ∧ y ∈ S := by
      simp [P, he, Sym2.toFinset_mk_eq, insert_subset_iff]
    rw [show (if s(x,y) ∈ P then 1 else 0 : ℕ) = (if x ∈ S ∧ y ∈ S then 1 else 0) by simp [pair]]
    simp only [Finset.mem_symmDiff, mem_edgeFinset, mem_edgeSet]
    by_cases xS : x ∈ S <;> by_cases yS : y ∈ S <;> by_cases g : G.Adj x y <;>
      simp [H, repair, ne, xS, yS, g]

private def headSet {n k : ℕ} (hk : k ≤ n) : Finset (Fin n) := univ.map (Fin.castLEEmb hk)

private lemma mem_prefix {n k : ℕ} {i : Fin n} (hk : k ≤ n) : i ∈ headSet hk ↔ i.val < k := by
  constructor
  · rintro hi; obtain ⟨j, _, rfl⟩ := mem_map.mp hi; exact j.isLt
  · intro hi; exact mem_map.mpr ⟨⟨i.val, hi⟩, mem_univ _, Fin.ext rfl⟩

private lemma prefix_choose {n k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ headSet hk, i.val = k.choose 2 := by
  simp only [headSet, sum_map, Fin.coe_castLEEmb, Fin.val_castLE]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]

private lemma durfee_head {n : ℕ} (d : Fin n → ℕ) (hd : Antitone d) :
    let P := univ.filter fun i => i.val ≤ d i
    headSet (show P.card ≤ n by simpa using card_le_univ P) = P := by
  classical
  let P := univ.filter fun i => i.val ≤ d i
  change headSet (k := P.card) _ = P
  ext i; rw [mem_prefix]; constructor
  · intro small; by_contra out
    have sub : P ⊆ Iio i := by
      intro j hj; rw [mem_Iio]; by_contra! ij
      exact out (mem_filter.mpr ⟨mem_univ _, (Fin.le_def.mp ij).trans
        (((mem_filter.mp hj).2).trans (hd ij))⟩)
    have := card_le_card sub; rw [Fin.card_Iio] at this; omega
  · intro hi
    have sub : Iic i ⊆ P := fun j hj => mem_filter.mpr ⟨mem_univ _,
      (Fin.le_def.mp (mem_Iic.mp hj)).trans ((mem_filter.mp hi).2.trans (hd (mem_Iic.mp hj)))⟩
    have := card_le_card sub; rw [Fin.card_Iic] at this; omega

private lemma opt_side {n : ℕ} (d : Fin n → ℕ) (hd : Antitone d) (A : Finset (Fin n)) :
    let P := univ.filter fun i => i.val ≤ d i
    P.card.choose 2 + ∑ i ∈ A, d i ≤ A.card.choose 2 + ∑ i ∈ P, d i := by
  classical
  let P := univ.filter fun i => i.val ≤ d i
  have bound (S : Finset (Fin n)) : S.card ≤ n := by simpa using card_le_univ S
  have peq : headSet (bound P) = P := durfee_head d hd
  let B := headSet (bound A)
  have topSum : ∑ i ∈ A, d i ≤ ∑ i ∈ B, d i := by
    rw [show B = univ.map (Fin.castLEEmb (bound A)) from rfl, sum_map]
    exact MetaMathlibExt.sum_castLE_le_sum_of_monotone (M := ℕᵒᵈ) hd A (bound A)
  let f (i : Fin n) : ℤ := i.val - (d i : ℤ)
  have opt : ∑ i ∈ P, f i ≤ ∑ i ∈ B, f i := by
    change (∑ i ∈ univ.filter (fun i => i.val ≤ d i), f i) ≤ _
    have hb : univ.filter (· ∈ B) = B := by ext; simp
    conv_rhs => rw [← hb, sum_filter]
    rw [sum_filter]; apply sum_le_sum; intro i _
    dsimp only [f]; split_ifs <;> omega
  have sa := prefix_choose (bound A)
  have sp := prefix_choose (bound P); rw [peq] at sp
  change P.card.choose 2 + ∑ i ∈ A, d i ≤ A.card.choose 2 + ∑ i ∈ P, d i
  change ∑ i ∈ B, i.val = A.card.choose 2 at sa
  simp only [f, sum_sub_distrib, ← Nat.cast_sum, sp, sa] at opt
  omega

private lemma splittance_eq_repair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (sorted : Antitone fun i => G.degree i) :
    let P := univ.filter fun i => i.val ≤ G.degree i
    G.splittance = changes G (repair G P) := by
  classical
  let P := univ.filter fun i => i.val ≤ G.degree i
  rw [splittance_as_inf]
  change sInf _ = changes G (repair G P)
  apply le_antisymm
  · apply Nat.sInf_le; exact ⟨repair G P, P, (repair_split G P).1, (repair_split G P).2, rfl⟩
  · apply le_csInf
    · exact ⟨_, repair G P, P, (repair_split G P).1, (repair_split G P).2, rfl⟩
    · rintro _ ⟨H, C, hc, hi, rfl⟩
      have best := repair_best (G := G) C.toFinset (by simpa using hc) (by simpa using hi)
      have order := opt_side (fun i => G.degree i) sorted C.toFinset
      change P.card.choose 2 + ∑ i ∈ C.toFinset, G.degree i ≤
        C.toFinset.card.choose 2 + ∑ i ∈ P, G.degree i at order
      have hP := cost G P; have hC := cost G C.toFinset
      change changes G (repair G P) ≤ changes G H
      omega

/-- **Splittance sequence of a degree list.** For an $n$-vertex graph with degrees in
nonincreasing order, the term at $0\le k\le n$ is
$\sigma_k=(k(k-1)+\sum_{i>k}d_i-\sum_{i\le k}d_i)/2$, with the vertices indexed from one.

Source: P. L. Hammer and B. Simeone, as stated in M. D. LaMar, *Split digraphs*,
[§1.2, equation (1), p. 3](https://arxiv.org/pdf/1005.2452v3#page=3). -/
@[expose] public def splittanceSequence {n : ℕ} (d : Fin n → ℕ) (k : Fin (n + 1)) : ℕ :=
  let A := univ.filter fun i : Fin n => i.val < k.val
  (k.val * (k.val - 1) + (∑ i ∈ Aᶜ, d i) - ∑ i ∈ A, d i) / 2

private lemma sequence_eq_cost {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : Fin (n + 1)) : splittanceSequence (fun i => G.degree i) k =
      changes G (repair G (headSet (Nat.le_of_lt_succ k.isLt))) := by
  classical
  let A := headSet (Nat.le_of_lt_succ k.isLt)
  have card : A.card = k.val := by simp [A, headSet]
  have eq : univ.filter (fun i : Fin n => i.val < k.val) = A := by ext; simp [A, mem_prefix]
  have h := cost G A
  have hs := sum_add_sum_compl A (fun i => G.degree i)
  have ht := G.sum_degrees_eq_twice_card_edges
  have twice : A.card.choose 2 * 2 = k.val * (k.val - 1) := by
    rw [card, Nat.choose_two_right, ← sum_range_id]; exact sum_range_id_mul_two _
  simp only [splittanceSequence, eq]
  change (_ + _ - _) / 2 = changes G (repair G A)
  omega

/-- **Hammer–Simeone splittance formula.** Let $d_1\ge\cdots\ge d_n$ be the degrees of a
finite simple graph in nonincreasing order, and take $m$ to be the last index with $d_m\ge m-1$
(or zero for the empty graph). The minimum number of edge edits to a split graph equals both
the minimum of the splittance sequence and its value at $m$.

Source: P. L. Hammer and B. Simeone, as stated in M. D. LaMar, *Split digraphs*,
[§1.2, equation (1) and Theorem 1.5, pp. 3–4](https://arxiv.org/pdf/1005.2452v3#page=3).
The Lean indexing is zero-based. -/
public theorem hammerSimeone_splittance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (sorted : Antitone fun i => G.degree i) :
    let d := fun i => G.degree i
    let P := univ.filter fun i : Fin n => i.val ≤ d i
    let m : Fin (n + 1) := ⟨P.card, by have := card_le_univ P; simpa using Nat.lt_succ_of_le this⟩
    IsLeast (Set.range (splittanceSequence d)) G.splittance ∧
      G.splittance = splittanceSequence d m := by
  classical
  let d := fun i => G.degree i
  let P := univ.filter fun i : Fin n => i.val ≤ d i
  have hn : P.card ≤ n := by simpa using card_le_univ P
  let m : Fin (n + 1) := ⟨P.card, Nat.lt_succ_of_le hn⟩
  have he : G.splittance = splittanceSequence d m := by
    rw [sequence_eq_cost, splittance_eq_repair G sorted]
    change changes G (repair G P) = changes G (repair G (headSet hn))
    rw [show headSet hn = P from durfee_head d sorted]
  refine ⟨⟨⟨m, he.symm⟩, ?_⟩, he⟩
  rintro _ ⟨k, rfl⟩
  rw [sequence_eq_cost, splittance_as_inf]
  let A := headSet (Nat.le_of_lt_succ k.isLt)
  apply Nat.sInf_le
  exact ⟨repair G A, A, (repair_split G A).1, (repair_split G A).2, rfl⟩

/-- **Zero splittance recognizes split graphs.** A finite simple graph needs no edits to be
split exactly when a clique and its independent complement already partition its vertices.

Source: M. D. LaMar, *Split digraphs*,
[§1.2, Definition 1.4 and following remark, p. 3](https://arxiv.org/pdf/1005.2452v3#page=3). -/
public theorem splittance_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.splittance = 0 ↔ ∃ C : Set V, G.IsClique C ∧ G.IsIndepSet Cᶜ := by
  classical
  let := Fintype.ofFinite V
  rw [splittance_as_inf]
  constructor
  · intro zero
    let J := repair G ∅
    obtain ⟨H, C, hc, hi, same⟩ := Nat.sInf_mem (s := {t : ℕ | ∃ (H : SimpleGraph V) (C : Set V),
        H.IsClique C ∧ H.IsIndepSet Cᶜ ∧ changes G H = t})
      ⟨changes G J, J, ((∅ : Finset V) : Set V), (repair_split G ∅).1, (repair_split G ∅).2, rfl⟩
    rw [zero, changes_finset, card_eq_zero, Finset.symmDiff_eq_empty, edgeFinset_inj] at same
    subst H; exact ⟨C, hc, hi⟩
  · rintro ⟨C, hc, hi⟩; apply Nat.eq_zero_of_le_zero; apply Nat.sInf_le
    exact ⟨G, C, hc, hi, by simp [changes]⟩

/-- **Hammer–Simeone degree criterion for a split graph.** Order the vertices by nonincreasing
degree, write $P$ for the first $m$ vertices, and let $m$ be the largest one-based index with
$d_m\ge m-1$ (zero if the graph is empty). The graph splits into a clique and an independent
set exactly when $\sum_{i\in P}d_i=m(m-1)+\sum_{i\notin P}d_i$.

Source: P. L. Hammer and B. Simeone, as stated in M. D. LaMar, *Split digraphs*,
[§1.2, Corollary 1.6 and its degree-sum identity, p. 4](https://arxiv.org/pdf/1005.2452v3#page=4). -/
public theorem exists_splitPartition_iff_degree_sum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (sorted : Antitone fun i => G.degree i) :
    let P := univ.filter fun i : Fin n => i.val ≤ G.degree i
    (∃ C : Set (Fin n), G.IsClique C ∧ G.IsIndepSet Cᶜ) ↔
      (∑ i ∈ P, G.degree i) = P.card * (P.card - 1) + ∑ i ∈ Pᶜ, G.degree i := by
  classical
  let P := univ.filter fun i : Fin n => i.val ≤ G.degree i
  have val : G.splittance = changes G (repair G P) := splittance_eq_repair G sorted
  have h := cost G P
  have hs := sum_add_sum_compl P (fun i => G.degree i)
  have ht := G.sum_degrees_eq_twice_card_edges
  have twice : P.card.choose 2 * 2 = P.card * (P.card - 1) := by
    rw [Nat.choose_two_right, Nat.div_two_mul_two_of_even P.card.even_mul_pred_self]
  rw [← splittance_eq_zero_iff, val]
  change changes G (repair G P) = 0 ↔ (∑ i ∈ P, G.degree i) = _ + ∑ i ∈ Pᶜ, G.degree i
  change changes G (repair G P) = 0 ↔ _ = P.card * (P.card - 1) + _
  omega

private lemma split_chromatic [Finite V] (G : SimpleGraph V) (C : Set V)
    (hc : G.IsClique C) (hi : G.IsIndepSet Cᶜ) : G.chromaticNumber = G.cliqueNum := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨K, hK, maxK⟩ := exists_max_image
    (univ.filter fun S : Finset V => G.IsClique S ∧ G.IsIndepSet (S : Set V)ᶜ)
    card ⟨C.toFinset, by simp [hc, hi]⟩
  obtain ⟨cl, ind⟩ := (mem_filter.mp hK).2
  have miss (x : V) (hx : x ∉ K) : ∃ y ∈ K, ¬ G.Adj x y := by
    by_contra! all
    have bigger : G.IsClique ((insert x K : Finset V) : Set V) := by
      rw [coe_insert]; exact cl.insert fun y hy _ => all y hy
    have less : G.IsIndepSet ((insert x K : Finset V) : Set V)ᶜ := by
      apply Set.Pairwise.mono _ ind
      intro v hv hvK; exact hv (mem_insert_of_mem hvK)
    have := maxK (insert x K) (mem_filter.mpr ⟨mem_univ _, bigger, less⟩)
    rw [card_insert_of_notMem hx] at this; omega
  let f (x : V) : K := if hx : x ∈ K then ⟨x, hx⟩ else
    ⟨(miss x hx).choose, (miss x hx).choose_spec.1⟩
  have avoid (x : V) (hx : x ∉ K) : ¬G.Adj x (f x).val := by
    simpa only [f, dite_eq_right hx] using (miss x hx).choose_spec.2
  let c := Coloring.mk f (G := G) (by
    intro x y hxy he
    have vals := congrArg Subtype.val he
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · exact hxy.ne (by simpa only [f, dite_eq_left hx, dite_eq_left hy] using vals)
    · exact avoid y hy (by rw [← vals, show (f x).val = x by simp [f, hx]]; exact hxy.symm)
    · exact avoid x hx (by rwa [vals, show (f y).val = y by simp [f, hy]])
    · exact ind hx hy hxy.ne hxy)
  apply le_antisymm _ G.cliqueNum_le_chromaticNumber
  have cap := cl.card_le_cliqueNum
  calc
    G.chromaticNumber ≤ (Fintype.card K : ℕ∞) := c.colorable.chromaticNumber_le
    _ ≤ _ := by rw [Fintype.card_coe]; exact_mod_cast cap

/-- **Graphs of zero splittance are perfect.** If no edge edits are needed to split a finite
simple graph into a clique and an independent set, every induced subgraph has chromatic number
equal to its clique number.

Source: M. D. LaMar, *Split digraphs*,
[§1, after Definition 1.1](https://arxiv.org/pdf/1005.2452v3#page=1), for perfection of split
graphs; zero splittance is Definition 1.4 on p. 3. -/
public theorem isPerfect_of_splittance_eq_zero [Fintype V] (G : SimpleGraph V)
    (h : G.splittance = 0) :
    MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted.IsPerfect G := by
  classical
  obtain ⟨C, hc, hi⟩ := G.splittance_eq_zero_iff.mp h
  intro S
  exact split_chromatic _ (Subtype.val ⁻¹' C)
    (fun _ hx _ hy hne => hc hx hy (Subtype.coe_ne_coe.mpr hne))
    (fun _ hx _ hy hne => hi hx hy (Subtype.coe_ne_coe.mpr hne))

end SimpleGraph
