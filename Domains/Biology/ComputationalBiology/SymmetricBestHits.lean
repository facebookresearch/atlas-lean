/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.TriangularlyConnected
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Symmetric best-hit graphs and clusters of orthologous groups

Take the genes of `g` genomes, after lineage-specific in-paralogs have been collapsed into
single genes, as a type `V` with a map `genome : V → ι` to the genomes, and score genes against
each other by `s : V → V → α` in a linear order. In the symmetric best-hit (SymBets) graph
`symBetGraph genome s`, two genes are adjacent when they lie in different genomes and each is a
best match of the other. A cluster of orthologous groups (COG) is a subgraph that is maximal
among the triangularly connected subgraphs and is not a single edge; triangle-paths and
triangularly connected subgraphs are defined in
`MathlibExt.Combinatorics.SimpleGraph.TriangularlyConnected`.

## Main results

- `colorable_symBetGraph`: for genomes indexed by a finite type `ι`, the SymBets graph has a
  proper coloring by `Fintype.card ι` colors, its genomes.
- `card_le_card_mul`: for finitely many genes in the genomes of a finite type `ι`, if each
  genome has at most `p` genes, then there are at most `Fintype.card ι * p` genes.
- `card_edgeFinset_symBetGraph_le` and `card_cliqueFinset_three_symBetGraph_le`: under the same
  hypotheses, the SymBets graph has at most `(Fintype.card ι).choose 2 * p ^ 2` edges and at
  most `(Fintype.card ι).choose 3 * p ^ 3` triangles.
- `existsUnique_isCOG_of_isNClique`: for a simple graph on a finite vertex type, every triangle
  of the graph is a triangle of exactly one COG.

Two distinct subgraphs that are each maximal among the triangularly connected subgraphs have
no common edge and no common triangle
(`SimpleGraph.Subgraph.disjoint_edgeSet_of_maximal_isTriangularlyConnected` and
`SimpleGraph.Subgraph.not_isNClique_of_maximal_isTriangularlyConnected`).

## Conventions

A best match of a gene `u` in another genome is any gene of that genome on which `s u` is
largest, so ties give several best matches. A COG is a subgraph of an arbitrary simple graph
here; the source applies the definition to the SymBets graph.

## Source

D. M. Kristensen, L. Kannan, M. K. Coleman, Y. I. Wolf, A. Sorokin, E. V. Koonin and
A. Mushegian, *A low-polynomial algorithm for assembling clusters of orthologous groups from
intergenomic symmetric best matches*, Bioinformatics 26 (2010), 1481–1487,
doi:10.1093/bioinformatics/btq229, Section 2.1 "Theory".
-/

@[expose] public section

open SimpleGraph

namespace Domains.Biology.ComputationalBiology.SymmetricBestHits

variable {V ι α : Type*}

/-- **Best match of a gene.** For genes `V` assigned to genomes by `genome : V → ι` and a
similarity score `s : V → V → α` valued in a linear order, where `s u w` scores gene `w`
against gene `u`, `IsBestMatch genome s u v` holds when `genome v ≠ genome u` and
`s u w ≤ s u v` for every gene `w` with `genome w = genome v`. Ties are not broken.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (symmetric best matches between genes in different genomes). -/
def IsBestMatch [LinearOrder α] (genome : V → ι) (s : V → V → α) (u v : V) : Prop :=
  genome v ≠ genome u ∧ ∀ w, genome w = genome v → s u w ≤ s u v

instance [Fintype V] [DecidableEq ι] [LinearOrder α] (genome : V → ι) (s : V → V → α)
    (u v : V) : Decidable (IsBestMatch genome s u v) :=
  inferInstanceAs (Decidable (genome v ≠ genome u ∧ ∀ w, genome w = genome v → s u w ≤ s u v))

/-- **Symmetric best-hit graph.** For `genome : V → ι` and a score `s : V → V → α` valued in a
linear order, `symBetGraph genome s` is the simple graph on the genes `V` in which `u` and `v`
are adjacent when `IsBestMatch genome s u v` and `IsBestMatch genome s v u`.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (the SymBets graph `G`). -/
def symBetGraph [LinearOrder α] (genome : V → ι) (s : V → V → α) : SimpleGraph V where
  Adj u v := IsBestMatch genome s u v ∧ IsBestMatch genome s v u
  symm := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  loopless := ⟨fun _ h => h.1.1 rfl⟩

instance [Fintype V] [DecidableEq ι] [LinearOrder α] (genome : V → ι) (s : V → V → α) :
    DecidableRel (symBetGraph genome s).Adj := fun u v =>
  inferInstanceAs (Decidable (IsBestMatch genome s u v ∧ IsBestMatch genome s v u))

/-- **Genome coloring of the symmetric best-hit graph.** For `genome : V → ι` and a score
`s : V → V → α` valued in a linear order, `genomeColoring genome s` is the coloring of
`symBetGraph genome s` by `ι` that gives each gene `v` the color `genome v`.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (the SymBets graph is `g`-partite, with one group of vertices per genome). -/
def genomeColoring [LinearOrder α] (genome : V → ι) (s : V → V → α) :
    (symBetGraph genome s).Coloring ι :=
  Coloring.mk genome fun h => h.1.1.symm

/-- **Cluster of orthologous groups.** For a simple graph `G` on `V` (in the source, the
symmetric best-hit graph), a subgraph `C` of `G` is a cluster of orthologous groups (COG) when
`Maximal SimpleGraph.Subgraph.IsTriangularlyConnected C` holds, that is, `C` is triangularly
connected and no strictly larger subgraph of `G` is, and `C` is not a single edge:
`C ≠ G.subgraphOfAdj h` for all vertices `u` and `v` and every `h : G.Adj u v`.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (definition of a COG, and the theorem on EdgeSearch on maximal triangularly
connected subgraphs). -/
def IsCOG (G : SimpleGraph V) (C : G.Subgraph) : Prop :=
  Maximal Subgraph.IsTriangularlyConnected C ∧
    ∀ ⦃u v : V⦄ (h : G.Adj u v), C ≠ G.subgraphOfAdj h

/-- **The symmetric best-hit graph is g-partite.** For genes `V` assigned to the genomes of a
finite type `ι` by `genome` and a score `s` valued in a linear order, `symBetGraph genome s` is
`Fintype.card ι`-colorable: the genome coloring `genomeColoring genome s` is proper.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 ("it is a g-partite graph"). -/
theorem colorable_symBetGraph [Fintype ι] [LinearOrder α] (genome : V → ι)
    (s : V → V → α) : (symBetGraph genome s).Colorable (Fintype.card ι) :=
  (genomeColoring genome s).colorable

/-- **Bound on the number of genes.** For a finite type `V` of genes assigned to the genomes
of a finite type `ι` by `genome`, if each genome `i` has at most `p` genes, that is,
`(Finset.univ.filter fun v => genome v = i).card ≤ p`, then
`Fintype.card V ≤ Fintype.card ι * p`.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 ("n ≤ gp"). -/
theorem card_le_card_mul [Fintype V] [Fintype ι] [DecidableEq ι] (genome : V → ι) {p : ℕ}
    (hp : ∀ i, (Finset.univ.filter fun v => genome v = i).card ≤ p) :
    Fintype.card V ≤ Fintype.card ι * p := by
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ p * ((Finset.univ : Finset V).image genome).card :=
        Finset.card_le_mul_card_image _ _ fun i _ => hp i
    _ ≤ p * Fintype.card ι := Nat.mul_le_mul_left _ (Finset.card_le_univ _)
    _ = Fintype.card ι * p := Nat.mul_comm _ _

/-- **Edge bound for the symmetric best-hit graph.** For a finite type `V` of genes assigned to
the genomes of a finite type `ι` by `genome` and a score `s` valued in a linear order, if each
genome `i` has at most `p` genes, that is, `(Finset.univ.filter fun v => genome v = i).card ≤ p`,
then `symBetGraph genome s` has at most `(Fintype.card ι).choose 2 * p ^ 2` edges.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (the number of edges `m` satisfies `O(m) = O(g ^ 2)`). -/
theorem card_edgeFinset_symBetGraph_le [Fintype V] [Fintype ι] [DecidableEq ι] [LinearOrder α]
    (genome : V → ι) (s : V → V → α) {p : ℕ}
    (hp : ∀ i, (Finset.univ.filter fun v => genome v = i).card ≤ p) :
    (symBetGraph genome s).edgeFinset.card ≤ (Fintype.card ι).choose 2 * p ^ 2 :=
  card_edgeFinset_le_of_coloring (genomeColoring genome s) hp

/-- **Triangle bound for the symmetric best-hit graph.** For a finite type `V` of genes assigned
to the genomes of a finite type `ι` by `genome` and a score `s` valued in a linear order, if
each genome `i` has at most `p` genes, that is,
`(Finset.univ.filter fun v => genome v = i).card ≤ p`, then `symBetGraph genome s` has at most
`(Fintype.card ι).choose 3 * p ^ 3` triangles (cliques with three vertices).

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (the number of triangles `t` satisfies `O(t) = O(g ^ 3)`). -/
theorem card_cliqueFinset_three_symBetGraph_le [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [LinearOrder α] (genome : V → ι) (s : V → V → α) {p : ℕ}
    (hp : ∀ i, (Finset.univ.filter fun v => genome v = i).card ≤ p) :
    ((symBetGraph genome s).cliqueFinset 3).card ≤ (Fintype.card ι).choose 3 * p ^ 3 :=
  card_cliqueFinset_le_of_coloring (genomeColoring genome s) hp 3

/-- **Every triangle lies in exactly one COG.** For a simple graph `G` on a finite vertex type
`V` and a triangle `t` of `G` (`G.IsNClique 3 t`), there is exactly one subgraph `C` of `G`
such that `IsCOG G C` and `t` is a triangle of `C` (`C.spanningCoe.IsNClique 3 t`).

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (proof of the theorem on EdgeSearch, Statement 2: each triangle belongs to a single
output subgraph). -/
theorem existsUnique_isCOG_of_isNClique [Finite V] {G : SimpleGraph V} {t : Finset V}
    (ht : G.IsNClique 3 t) : ∃! C : G.Subgraph, IsCOG G C ∧ C.spanningCoe.IsNClique 3 t := by
  obtain ⟨C, hle, hmax⟩ := Subgraph.exists_maximal_isTriangularlyConnected_ge
    (Subgraph.isTriangularlyConnected_induce_of_isNClique ht)
  have htC : C.spanningCoe.IsNClique 3 t :=
    ⟨fun x hx y hy hxy => hle.2 ⟨hx, hy, ht.isClique hx hy hxy⟩, ht.card_eq⟩
  refine ⟨C, ⟨⟨hmax, fun u v h hC => ?_⟩, htC⟩, fun C' hC' => ?_⟩
  · classical
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht.card_eq
    have h1 : C.Adj a b := htC.isClique (by simp) (by simp) hab
    have h2 : C.Adj a c := htC.isClique (by simp) (by simp) hac
    rw [hC, subgraphOfAdj_adj] at h1 h2
    exact hbc (Sym2.congr_right.1 (h1.symm.trans h2))
  · by_contra hne
    exact Subgraph.not_isNClique_of_maximal_isTriangularlyConnected hC'.1.1 hmax hne hC'.2 htC

end Domains.Biology.ComputationalBiology.SymmetricBestHits
