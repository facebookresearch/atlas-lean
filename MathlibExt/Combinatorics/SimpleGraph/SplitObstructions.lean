/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Forbidden induced subgraphs of split and pseudo-split graphs

Choose a maximum clique, breaking ties by the sum of its vertex degrees. An uncovered edge
then yields one of two disjoint edges, a square or a pentagon as an induced subgraph. If only
the first two obstructions are excluded, an induced pentagon organizes the entire graph.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} {G : SimpleGraph V}

-- The complement of the square consists of its two disjoint diagonals.
private abbrev twoEdges := (cycleGraph 4)ᶜ

private instance : DecidableRel (cycleGraph 4)ᶜ.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬(cycleGraph 4).Adj i j))

private lemma matching {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (ac : ¬G.Adj a c) (ad : ¬G.Adj a d) (bc : ¬G.Adj b c) (bd : ¬G.Adj b d) : twoEdges ⊴ G := by
  let f : Fin 4 → V := ![a, c, b, d]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [f] <;> grind [G.adj_comm]
  · intro i j; change G.Adj (f i) (f j) ↔ _
    fin_cases i <;> fin_cases j <;>
      norm_num [f, twoEdges, compl_adj, cycleGraph_adj, Fin.ext_iff] <;>
      grind [G.adj_comm]

private lemma square {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (da : G.Adj d a) (ac : ¬G.Adj a c) (bd : ¬G.Adj b d) (an : a ≠ c) (bn : b ≠ d) :
    cycleGraph 4 ⊴ G := by
  let f : Fin 4 → V := ![a, b, c, d]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  · intro i j; change G.Adj (f i) (f j) ↔ _
    fin_cases i <;> fin_cases j <;> norm_num [f, cycleGraph_adj, Fin.ext_iff] <;> grind [G.adj_comm]

private lemma pentagon {a b c d e : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (de : G.Adj d e) (ea : G.Adj e a) (ac : ¬G.Adj a c) (ad : ¬G.Adj a d) (bd : ¬G.Adj b d)
    (be : ¬G.Adj b e) (ce : ¬G.Adj c e) : cycleGraph 5 ⊴ G := by
  let f : Fin 5 → V := ![a, b, c, d, e]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [f] <;> grind [G.adj_comm]
  · intro i j; change G.Adj (f i) (f j) ↔ _
    fin_cases i <;> fin_cases j <;> norm_num [f, cycleGraph_adj, Fin.ext_iff] <;> grind [G.adj_comm]

private abbrev Split (G : SimpleGraph V) := ∃ S : Set V, G.IsClique S ∧ G.IsIndepSet Sᶜ

private lemma hered {W : Type*} {H : SimpleGraph W} (f : H ↪g G) (h : Split G) : Split H := by
  obtain ⟨S, hc, hi⟩ := h
  exact ⟨f ⁻¹' S, fun _ hx _ hy ne => f.map_rel_iff.mp (hc hx hy (f.injective.ne ne)),
    fun _ hx _ hy ne adj => hi hx hy (f.injective.ne ne) (f.map_rel_iff.mpr adj)⟩

private lemma forbid_of_split (sp : Split G) :
    (¬twoEdges ⊴ G) ∧ (¬cycleGraph 4 ⊴ G) ∧ (¬cycleGraph 5 ⊴ G) := by
  have finiteCheck {n : ℕ} (H : SimpleGraph (Fin n))
      (no : ∀ s : Finset (Fin n), ¬(H.IsClique s ∧ H.IsIndepSet (sᶜ : Finset _))) : ¬H ⊴ G := by
    classical
    rintro ⟨p⟩; obtain ⟨s, c, i⟩ := hered p sp
    exact no s.toFinset (by simpa using And.intro c i)
  exact ⟨finiteCheck _ (by decide +kernel), finiteCheck _ (by decide +kernel),
    finiteCheck _ (by decide +kernel)⟩

-- For adjacent x, y outside a clique S, their neighborhoods in S are comparable: two
-- witnesses to incomparability would complete an induced square.
private lemma nested {S : Finset V} (cl : G.IsClique S) (no : ¬cycleGraph 4 ⊴ G) {x y : V}
    (xo : x ∉ S) (yo : y ∉ S) (xy : G.Adj x y) :
    (∀ a ∈ S, G.Adj y a → G.Adj x a) ∨ (∀ a ∈ S, G.Adj x a → G.Adj y a) := by
  classical
  by_contra! h; obtain ⟨⟨a, ha, ya, xa⟩, b, hb, xb, yb⟩ := h
  have ne : a ≠ b := by rintro rfl; contradiction
  exact no (square xy ya (cl ha hb ne) xb.symm xa yb (fun eq => xo (eq ▸ ha))
    (fun eq => yo (eq ▸ hb)))

private lemma outside_contra [Fintype V] [DecidableRel G.Adj] {S : Finset V}
    (maxC : G.IsMaximumClique S)
    (maxD : ∀ B, G.IsMaximumClique B → ∑ i ∈ B, G.degree i ≤ ∑ i ∈ S, G.degree i)
    (nm : ¬twoEdges ⊴ G) (nc : ¬cycleGraph 4 ⊴ G) (np : ¬cycleGraph 5 ⊴ G) {x y : V}
    (xo : x ∉ S) (yo : y ∉ S) (xy : G.Adj x y) (nested : ∀ a ∈ S, G.Adj y a → G.Adj x a) :
    False := by
  classical
  obtain ⟨a, ha, xa⟩ : ∃ a ∈ S, ¬G.Adj x a := by
    by_contra! all
    have cl : G.IsClique (insert x S : Finset V) := by
      simpa using maxC.isClique.insert (fun w hw _ => all w hw)
    have h := maxC.maximum _ cl; rw [card_insert_of_notMem xo] at h; omega
  have ya : ¬G.Adj y a := fun h => xa (nested a ha h)
  -- The smaller missing-neighbor set is exactly {a}, since two common nonneighbors
  -- in the clique would give 2K₂. Replacing a by x therefore preserves clique size.
  let R := S.erase a
  have cx : ∀ w ∈ R, G.Adj x w := by
    intro w hw; by_contra xw
    have ⟨wa, ws⟩ := mem_erase.mp hw
    exact nm (matching xy (maxC.isClique ha ws wa.symm) xa xw ya (fun yw => xw (nested w ws yw)))
  have xoR : x ∉ R := fun h => xo (mem_erase.mp h).2
  let B := insert x R
  have clR : G.IsClique R := maxC.isClique.subset (by exact_mod_cast erase_subset a S)
  have clB : G.IsClique B := by simpa [B] using clR.insert (fun w hw _ => cx w hw)
  have sizeR := card_erase_add_one ha
  have sizeB : B.card = S.card := (card_insert_of_notMem xoR).trans sizeR
  have yoB : y ∉ B := by simp [B, Ne.symm xy.ne, R, yo]
  obtain ⟨b, hb, yb⟩ : ∃ b ∈ R, ¬G.Adj y b := by
    by_contra! all
    have cl : G.IsClique (insert y B : Finset V) := by
      simpa [B] using clB.insert (fun u hu _ => by
        obtain rfl | mem := mem_insert.mp hu; exacts [xy.symm, all _ mem])
    have h := maxC.maximum _ cl; rw [card_insert_of_notMem yoB, sizeB] at h; omega
  have ab := maxC.isClique ha (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm
  have xb := cx b hb
  -- If a neighbor z of a misses x, then yz is forced. According as bz is present or
  -- absent, we get an induced square or pentagon. Thus x strictly dominates a in degree.
  have grow : G.neighborFinset a ⊂ G.neighborFinset x := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, fun eq =>
      ya ((G.mem_neighborFinset a y).mp (eq ▸ (G.mem_neighborFinset x y).mpr xy)).symm⟩
    intro z hz; rw [mem_neighborFinset] at hz ⊢; by_contra xz
    have zy : G.Adj y z := by
      by_contra yz; exact nm (matching xy hz xa xz ya yz)
    by_cases bz : G.Adj b z
    · exact nc (square zy bz.symm xb.symm xy yb (fun e => xz e.symm)
        (fun eq => yo ((eq ▸ (mem_erase.mp hb).2))) (fun eq => xa (eq ▸ hz.symm)))
    · exact np (pentagon xy zy hz.symm ab xb.symm xz xa ya yb (fun e => bz e.symm))
  have deg := card_lt_card grow
  simp only [card_neighborFinset_eq_degree] at deg
  have best := maxD B ⟨clB, fun Q cq => sizeB ▸ maxC.maximum Q cq⟩
  rw [sum_insert xoR] at best
  have eq := sum_erase_add S (fun i => G.degree i) ha
  change (∑ i ∈ R, G.degree i) + G.degree a = _ at eq; omega

/-- **Forbidden induced subgraphs of split graphs.** A finite simple graph has a partition
into a clique and an independent set if and only if it has no induced $2K_2$, $C_4$ or $C_5$.
Here $2K_2$ is represented as the complement of $C_4$.

Source: S. Földes and P. L. Hammer's characterization as stated in K. L. Collins, A. N. Trenk
and R. Whitman, [*Split graphs and Block Representations*, §2.2, p. 4](https://arxiv.org/pdf/2211.02170#page=4).
Their degree-sequence convention omits isolated vertices; the statement here includes them. -/
public theorem splitPartition_iff_forbidden_induced [Finite V] :
    (∃ S : Set V, G.IsClique S ∧ G.IsIndepSet Sᶜ) ↔
      (¬(cycleGraph 4)ᶜ ⊴ G) ∧ (¬cycleGraph 4 ⊴ G) ∧ (¬cycleGraph 5 ⊴ G) := by
  classical
  let := Fintype.ofFinite V
  refine ⟨forbid_of_split, ?_⟩; rintro ⟨nm, nc, np⟩
  let K := univ.filter G.IsMaximumClique
  obtain ⟨B, big⟩ := G.maximumClique_exists
  obtain ⟨S, hs, best⟩ := K.exists_max_image (fun T => ∑ i ∈ T, G.degree i)
    ⟨B, mem_filter.mpr ⟨mem_univ _, big⟩⟩
  have maxC := (mem_filter.mp hs).2
  have maxD (B) (h : G.IsMaximumClique B) := best B (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine ⟨S, maxC.isClique, ?_⟩; intro x hx y hy _ xy
  rcases nested maxC.isClique nc hx hy xy with sub | sub
  · exact outside_contra maxC maxD nm nc np hx hy xy sub
  · exact outside_contra maxC maxD nm nc np hy hx xy.symm sub

private abbrev Full (p : cycleGraph 5 ↪g G) := {v | ∀ i, G.Adj v (p i)}
private abbrev Anti (p : cycleGraph 5 ↪g G) := {v | ∀ i, ¬G.Adj v (p i)}

private abbrev Core (p : cycleGraph 5 ↪g G) :=
  G.IsClique (Full p) ∧ G.IsIndepSet (Anti p) ∧ ∀ z ∉ Set.range p, z ∈ Full p ∨ z ∈ Anti p

-- The 32 possible neighborhoods on a pentagon: every mixed one, together with three
-- vertices of that pentagon, induces a square or a pair of disjoint edges.
private lemma mask_check (M : Finset (Fin 5)) (mixed : M ≠ univ ∧ M ≠ ∅) :
    (∃ i j k : Fin 5, i ∈ M ∧ k ∈ M ∧ j ∉ M ∧ (cycleGraph 5).Adj i j ∧
      (cycleGraph 5).Adj j k ∧ ¬(cycleGraph 5).Adj i k ∧ i ≠ k) ∨
    (∃ i j k : Fin 5, i ∈ M ∧ j ∉ M ∧ k ∉ M ∧ (cycleGraph 5).Adj j k ∧
      ¬(cycleGraph 5).Adj i j ∧ ¬(cycleGraph 5).Adj i k) := by
  revert M; decide +kernel

private lemma core_of_free (nm : ¬twoEdges ⊴ G) (nc : ¬cycleGraph 4 ⊴ G) (p : cycleGraph 5 ↪g G) :
    Core p := by
  classical
  have edge := p.map_rel_iff.mpr (by decide : (cycleGraph 5).Adj 0 1)
  have miss : ¬G.Adj (p 0) (p 2) := fun h =>
    (by decide : ¬(cycleGraph 5).Adj 0 2) (p.map_rel_iff.mp h)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb ne; by_contra ab
    exact nc (square (ha 0) (hb 0).symm (hb 2) (ha 2).symm ab miss ne (p.injective.ne (by decide)))
  · intro a ha b hb _ ab; exact nm (matching ab edge (ha 0) (ha 1) (hb 0) (hb 1))
  · intro z out
    let M := univ.filter fun i => G.Adj z (p i)
    have mem (i) : i ∈ M ↔ G.Adj z (p i) := by simp [M]
    by_cases full : M = univ
    · exact Or.inl fun i => (mem i).mp (full ▸ mem_univ i)
    by_cases empty : M = ∅
    · exact Or.inr fun i zi => by
        have hi := (mem i).mpr zi; rw [empty] at hi; exact notMem_empty i hi
    obtain ⟨i, j, k, hi, hk, hj, ij, jk, ik, ne⟩ | ⟨i, j, k, hi, hj, hk, jk, ij, ik⟩ :=
      mask_check M ⟨full, empty⟩
    · exact False.elim (nc (square ((mem i).mp hi) (p.map_rel_iff.mpr ij) (p.map_rel_iff.mpr jk)
        ((mem k).mp hk).symm (fun e => hj ((mem j).mpr e)) (fun e => ik (p.map_rel_iff.mp e))
        (fun eq => out ⟨j, eq.symm⟩) (p.injective.ne ne)))
    · exact False.elim (nm (matching ((mem i).mp hi) (p.map_rel_iff.mpr jk)
        (fun e => hj ((mem j).mpr e)) (fun e => hk ((mem k).mpr e))
        (fun e => ij (p.map_rel_iff.mp e)) (fun e => ik (p.map_rel_iff.mp e))))

-- Color an obstruction's vertices by their location: clique side, independent side, or
-- core. In each of 2K₂, C₄ and C₅ the only compatible labeling is entirely in the core.
private abbrev rigid {n : ℕ} (H : SimpleGraph (Fin n)) := ∀ f : Fin n → Fin 3,
  (∀ i j, i ≠ j → f i = 0 → f j ≠ 1 → H.Adj i j) →
  (∀ i j, i ≠ j → f i = 1 → f j ≠ 0 → ¬H.Adj i j) → ∀ i, f i = 2

private lemma inside {p : cycleGraph 5 ↪g G} (ok : Core p) {n : ℕ} {H : SimpleGraph (Fin n)}
    (h : rigid H) (e : H ↪g G) : Set.range e ⊆ Set.range p := by
  classical
  let f (i) : Fin 3 := if e i ∈ Set.range p then 2 else if e i ∈ Full p then 0 else 1
  have label (i) : (f i = 2 ↔ e i ∈ Set.range p) ∧ (f i = 0 → e i ∈ Full p) ∧
      (f i = 1 → e i ∈ Anti p) := by
    by_cases core : e i ∈ Set.range p
    · rw [show f i = 2 by simp only [f, core, ite_true]]
      exact ⟨iff_of_true rfl core, fun h => (by decide : (2 : Fin 3) ≠ 0) h |>.elim,
        fun h => (by decide : (2 : Fin 3) ≠ 1) h |>.elim⟩
    · by_cases full : e i ∈ Full p
      · rw [show f i = 0 by simp only [f, core, full, ite_false, ite_true]]
        exact ⟨iff_of_false (by decide) core, fun _ => full,
          fun h => (by decide : (0 : Fin 3) ≠ 1) h |>.elim⟩
      · rw [show f i = 1 by simp only [f, core, full, ite_false]]
        exact ⟨iff_of_false (by decide) core, fun h => (by decide : (1 : Fin 3) ≠ 0) h |>.elim,
          fun _ => (ok.2.2 _ core).resolve_left full⟩
  have all := h f (by
    intro i j ne fi fj; apply e.map_rel_iff.mp
    by_cases c : e j ∈ Set.range p
    · obtain ⟨k, eq⟩ := c; rw [← eq]; exact (label i).2.1 fi k
    · have f0 : f j = 0 := by dsimp [f] at fj ⊢; split_ifs at * <;> simp_all
      exact ok.1 ((label i).2.1 fi) ((label j).2.1 f0) (e.injective.ne ne)) (by
    intro i j ne fi fj ij
    by_cases c : e j ∈ Set.range p
    · obtain ⟨k, eq⟩ := c; exact (label i).2.2 fi k (eq.symm ▸ e.map_rel_iff.mpr ij)
    · have f1 : f j = 1 := by dsimp [f] at fj ⊢; split_ifs at * <;> simp_all
      exact ok.2.1 ((label i).2.2 fi) ((label j).2.2 f1) (e.injective.ne ne) (e.map_rel_iff.mpr ij))
  rintro _ ⟨i, rfl⟩; exact (label i).1.mp (all i)

private lemma into_core {p : cycleGraph 5 ↪g G} (ok : Core p) {n : ℕ} {H : SimpleGraph (Fin n)}
    (h : rigid H) (e : H ↪g G) : H ⊴ cycleGraph 5 := by
  classical
  exact ⟨SimpleGraph.Embedding.comp p.isoInduceRange.symm.toRelEmbedding
    (e.codRestrict (Set.range p) (Set.range_subset_iff.mp (inside ok h e)))⟩

private lemma no_four {H : SimpleGraph (Fin 4)} (p : H ⊴ cycleGraph 5)
    (no : ∀ f : Fin 4 → Fin 5, Function.Injective f →
      ¬∀ i j, (cycleGraph 5).Adj (f i) (f j) ↔ H.Adj i j) : False := by
  obtain ⟨e⟩ := p; exact no e e.injective (fun _ _ => e.map_rel_iff)

/-- **Structure of pseudo-split graphs.** A finite simple graph has neither an induced square
nor an induced pair of disjoint edges exactly when it is split or has an induced pentagon
such that every outside vertex sees all or none of the pentagon. The vertices seeing all
form a clique and those seeing none form an independent set. Edges between those two sets
are unrestricted.

Sources:
- H. Ibrahim, *Characterisations for split graphs and unbalanced split graphs*,
  [§4.1, Theorem 15, p. 11](https://arxiv.org/pdf/2107.10660#page=11), states the partition
  under a connected-graph convention, citing Blázsik, Hujter, Pluhár and Tuza, and Maffray
  and Preissmann.
- K. L. Collins, A. N. Trenk and R. Whitman, *Split graphs and Block Representations*,
  [§2.2, Theorems 2.6 and 2.10(ii) and Definition 2.7, p. 5](https://arxiv.org/pdf/2211.02170#page=5),
  give the split or pentagon characterization without assuming connectedness. Their degree
  sequences omit isolated vertices; the statement here retains them. -/
public theorem pseudoSplit_iff_split_or_pentagon [Finite V] :
    ((¬(cycleGraph 4)ᶜ ⊴ G) ∧ ¬cycleGraph 4 ⊴ G) ↔
      (∃ S : Set V, G.IsClique S ∧ G.IsIndepSet Sᶜ) ∨ ∃ p : cycleGraph 5 ↪g G,
        G.IsClique {v | ∀ i, G.Adj v (p i)} ∧ G.IsIndepSet {v | ∀ i, ¬G.Adj v (p i)} ∧
        ∀ v ∉ Set.range p, (∀ i, G.Adj v (p i)) ∨ (∀ i, ¬G.Adj v (p i)) := by
  constructor
  · rintro ⟨nm, nc⟩; by_cases c5 : cycleGraph 5 ⊴ G
    · obtain ⟨p⟩ := c5; exact Or.inr ⟨p, core_of_free nm nc p⟩
    · exact Or.inl (splitPartition_iff_forbidden_induced.mpr ⟨nm, nc, c5⟩)
  · rintro (sp | ⟨p, ok⟩)
    · exact ⟨(forbid_of_split sp).1, (forbid_of_split sp).2.1⟩
    · refine ⟨?_, ?_⟩ <;> rintro ⟨e⟩
      · exact no_four (into_core ok (by unfold rigid; decide +kernel) e) (by decide +kernel)
      · exact no_four (into_core ok (by unfold rigid; decide +kernel) e) (by decide +kernel)

/-- **Uniqueness of the pentagon in a pseudo-split graph.** If a simple graph has no induced
$C_4$ or $2K_2$, any two induced pentagons have the same vertex set.
This is uniqueness of the set, not of its cyclic ordering.

Source: Y. Cao, H. Chen and S. Wang, *Self-complementary (Pseudo-)Split Graphs*,
[§2, paragraph before Proposition 2.6, p. 5](https://arxiv.org/pdf/2312.10413#page=5),
for uniqueness of the pseudo-split partition when its pentagon part is nonempty. The
statement for infinite graphs is not stated in the source and is proved here. -/
public theorem pentagon_range_eq_of_no_twoEdges_no_square
    (nm : ¬(cycleGraph 4)ᶜ ⊴ G) (nc : ¬cycleGraph 4 ⊴ G) (p q : cycleGraph 5 ↪g G) :
    Set.range p = Set.range q := by
  have h : rigid (cycleGraph 5) := by unfold rigid; decide +kernel
  exact Set.Subset.antisymm (inside (core_of_free nm nc q) h p) (inside (core_of_free nm nc p) h q)

/-- **Single-vertex deletions that split a pseudo-split graph.** In a finite simple graph
with no induced $C_4$ or $2K_2$, suppose $P$ is an induced pentagon.
Deleting $v$ leaves a clique–independent-set partition exactly when $v$ belongs to $P$.

Source: K. L. Collins, A. N. Trenk and R. Whitman, *Split graphs and Block Representations*,
[§2.2, p. 4](https://arxiv.org/pdf/2211.02170#page=4), for the three forbidden induced subgraphs
of split graphs. The deletion criterion using the unique pentagon is not stated there and
is proved here. -/
public theorem splitPartition_delete_iff_mem_pentagon [Finite V] (p : cycleGraph 5 ↪g G)
    (nm : ¬(cycleGraph 4)ᶜ ⊴ G) (nc : ¬cycleGraph 4 ⊴ G) (v : V) :
    (∃ S : Set ↥({v}ᶜ : Set V), (G.induce {v}ᶜ).IsClique S ∧ (G.induce {v}ᶜ).IsIndepSet Sᶜ) ↔
      v ∈ Set.range p := by
  let j : G.induce {v}ᶜ ↪g G := Embedding.induce _
  constructor
  · intro split; by_contra outside
    have avoid (i) : p i ≠ v := fun eq => outside ⟨i, eq⟩
    have q : cycleGraph 5 ↪g G.induce {v}ᶜ := p.codRestrict _ avoid
    exact (forbid_of_split split).2.2 ⟨q⟩
  · intro on; apply splitPartition_iff_forbidden_induced.mpr
    refine ⟨fun h => nm (h.trans j.isIndContained), fun h => nc (h.trans j.isIndContained), ?_⟩
    rintro ⟨q⟩
    rw [pentagon_range_eq_of_no_twoEdges_no_square nm nc p (j.comp q)] at on
    obtain ⟨i, eq⟩ := on; exact (q i).property eq

end SimpleGraph
