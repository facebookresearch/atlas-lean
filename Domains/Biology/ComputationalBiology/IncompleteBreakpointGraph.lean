/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.IntermediateGenomes
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.List.Rotate

/-!
# Incomplete multi-colour breakpoint graphs

Ragout orders and orients the contigs of a fragmented assembly with the help of related reference
genomes. All genomes are written in the alphabet of synteny blocks, the elements of a type `β`: a
chromosome (`Chromosome`) is a linear or cyclic sequence of signed blocks, and a genome (`Genome`)
is a list of chromosomes, the contigs for the target assembly. A block `b` has two extremities,
its head `b^h = (b, true)` and its tail `b^t = (b, false)`. A forward block is read from its tail
to its head (`leftEnd`, `rightEnd`), and consecutive blocks `xᵢ, xᵢ₊₁` of a chromosome form the
adjacency `{r(xᵢ), ℓ(xᵢ₊₁)}` (`Chromosome.adjacencies`), a circular chromosome having the closing
adjacency `{r(xₙ), ℓ(x₁)}` too. A nonempty linear chromosome has two ends, `ℓ(x₁)` and `r(xₙ)`
(`Chromosome.ends`).

The incomplete multi-colour breakpoint graph `BG(A, P₁, …, P_k)` of an assembly `A` and reference
genomes `P₁, …, P_k` (`incompleteBreakpointGraph`) has the block extremities `β × Bool` as
vertices and, for each colour `c ∈ {red, P₁, …, P_k}` (`Colour`), the edges of the adjacency graph
(`adjGraph`) of the genome of colour `c`, red for `A`. The blocks are filtered (`IsFiltered`) when
every block occurs exactly once in `A` (`Genome.ContainsEachOnce`) and at most once in each `P_c`.

## Main results

* `incompleteBreakpointGraph_neighborSet_subsingleton`: for filtered blocks, every vertex has at
  most one incident edge of each colour.
* `isMatching_of_containsEachOnce`: if every block occurs exactly once in a genome, the edges of its
  adjacency graph form a matching covering all extremities except the two ends of each nonempty
  linear chromosome, and these ends lie on no edge; `isPerfectMatching_top`: if moreover every
  chromosome is circular, the edges form a perfect matching.
* `forall_not_adj_red_iff`: for filtered blocks, the vertices with no red edge are exactly the ends
  of the contigs of the assembly.
* `isPerfectMatching_top_iff`: if every block occurs exactly once in the assembly, a graph
  containing its red edges is a perfect matching exactly when its other edges lie between contig
  ends and form a perfect matching of them. `support_sdiff_subset`: for such an assembly, the edges
  that a graph with at most one edge at each vertex adds to the red edges join contig ends;
  `neighborSet_subsingleton_sup`: conversely, if every block occurs at most once in the assembly,
  adding a matching between contig ends to the red edges keeps at most one edge at each vertex.
  `isMatching_sdiff_of_isCircular` applies `isPerfectMatching_top_iff` to a circular target genome
  with every block once that has all adjacencies of the assembly.
* `sup_adjGraph_eq_breakpointGraph`: for two genomes in which every block occurs at most once, the
  union of their adjacency graphs is the breakpoint graph `IntermediateGenomes.breakpointGraph` of
  the two genomes as involutions (`partner`).

## Implementation notes

The edges are kept colour by colour, as a family of simple graphs, so that two extremities adjacent
in several genomes are joined by one edge of each of those colours. The blocks are all elements of
`β`: blocks absent from the assembly are assumed to be filtered out already. The reading direction
of a forward block is this module's convention. References may have several chromosomes, each
linear or circular.

## References

* M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool for
  bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Sections 2.1, 2.2.1 and 2.2.4 and
  Fig. 1.
* P. Feijão, BMC Bioinformatics 16 (Suppl. 14) (2015) S3, Preliminaries: the circular breakpoint
  graph that `IntermediateGenomes.breakpointGraph` formalizes.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.IncompleteBreakpointGraph

open SimpleGraph

variable {β : Type*}

/-! ### Signed blocks, chromosomes and genomes -/

/-- **Left end of a signed block.** A signed block `x = (b, o)` is the block `b` read forwards
(`o = true`, written `+b`) or backwards (`o = false`, written `-b`). The extremity `(b, true)` is
the head `b^h` of `b` and `(b, false)` its tail `b^t`. This module reads a forward block from its
tail to its head, so the left end `ℓ(x)` of `+b` is `b^t` and that of `-b` is `b^h`.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1 (the head and tail
vertices of a synteny block); the reading direction of a forward block is this module's convention.
-/
def leftEnd (x : β × Bool) : β × Bool := (x.1, !x.2)

/-- **Right end of a signed block.** The extremity `r(x)` at which reading the signed block `x`
ends: the head `b^h` of `+b` and the tail `b^t` of `-b` (see `leftEnd`).

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1 (the head and tail
vertices of a synteny block); the reading direction of a forward block is this module's convention.
-/
def rightEnd (x : β × Bool) : β × Bool := (x.1, x.2)

/-- **Chromosome of signed synteny blocks.** A sequence `blocks` of signed blocks, read as a linear
sequence when `circular` is `false` (a contig of an assembly, or a linear chromosome) and as a
cyclic sequence when `circular` is `true`.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.1 (the assembly is a set
of contigs, each a sequence of synteny blocks; a reference sequence is a list of signed numbers) and
Fig. 1 (reference genomes as cyclic permutations of synteny blocks). -/
structure Chromosome (β : Type*) where
  blocks : List (β × Bool)
  circular : Bool

namespace Chromosome

/-- **Adjacencies of a chromosome.** For a chromosome with blocks `x₁, …, xₙ`, the unordered pairs
`{r(xᵢ), ℓ(xᵢ₊₁)}` of the right end of a block and the left end of the next block, and, when the
chromosome is circular and `n ≥ 1`, also the pair `{r(xₙ), ℓ(x₁)}` that closes the cycle.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1 (an edge connects the
vertices of adjacent synteny blocks). -/
def adjacencies (ch : Chromosome β) : List (Sym2 (β × Bool)) :=
  List.zipWith (fun x y => s(rightEnd x, leftEnd y)) ch.blocks
    (if ch.circular then ch.blocks.rotate 1 else ch.blocks.tail)

/-- **Ends of a chromosome.** For a linear chromosome with blocks `x₁, …, xₙ` and `n ≥ 1`, the left
end `ℓ(x₁)` of its first block and the right end `r(xₙ)` of its last block. A circular chromosome,
and the empty one, have no ends.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1 (the vertices that
correspond to the ends of contigs). -/
def ends (ch : Chromosome β) : List (β × Bool) :=
  if ch.circular then [] else
    match ch.blocks with
    | [] => []
    | x :: t => [leftEnd x, rightEnd ((x :: t).getLast (List.cons_ne_nil x t))]

end Chromosome

/-- **Genome in the alphabet of synteny blocks.** A list of chromosomes: the contigs of an assembly,
or the chromosomes of a reference genome.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.1. -/
abbrev Genome (β : Type*) := List (Chromosome β)

namespace Genome

/-- **Blocks of a genome.** The blocks of all chromosomes of `g`, signs forgotten, with their
multiplicities.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.1 (sequences in the
alphabet of synteny blocks). -/
def blocks (g : Genome β) : List β := g.flatMap fun ch => ch.blocks.map Prod.fst

/-- **Adjacencies of a genome.** The adjacencies of all chromosomes of `g`
(`Chromosome.adjacencies`).

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1. -/
def adjacencies (g : Genome β) : List (Sym2 (β × Bool)) := g.flatMap Chromosome.adjacencies

/-- **Ends of a genome.** The ends of all chromosomes of `g` (`Chromosome.ends`): for an assembly,
the block extremities at the ends of its contigs.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1 (the vertices that
correspond to the ends of contigs). -/
def ends (g : Genome β) : List (β × Bool) := g.flatMap Chromosome.ends

/-- **Genome with every block exactly once.** Every block of `β` occurs in `g`, and in only one
position: the assumption on the assembly after filtering, and a property of a complete target
genome.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Sections 2.1 and 2.2.1 (after
filtering, every remaining block occurs in the target assembly and has no second copy). -/
def ContainsEachOnce (g : Genome β) : Prop := g.blocks.Nodup ∧ ∀ b, b ∈ g.blocks

/-- **Circular genome.** Every chromosome of `g` is circular.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Fig. 1 (genomes as cyclic
permutations of synteny blocks). -/
def IsCircular (g : Genome β) : Prop := ∀ ch ∈ g, ch.circular = true

end Genome

/-! ### The incomplete multi-colour breakpoint graph -/

/-- **Adjacency graph of a genome.** The simple graph on block extremities in which two distinct
extremities are adjacent when they form an adjacency of `g`: the edges of one colour of the
breakpoint graph.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1. -/
def adjGraph (g : Genome β) : SimpleGraph (β × Bool) :=
  SimpleGraph.fromRel fun u v => s(u, v) ∈ g.adjacencies

/-- **Edge colours.** The `k + 1` colours of the breakpoint graph of an assembly and `k` reference
genomes: `none` is red, the colour of the assembly, and `some c` is the colour of the reference
genome `P_c`.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1. -/
abbrev Colour (k : ℕ) := Option (Fin k)

/-- **Incomplete multi-colour breakpoint graph.** For an assembly `A` and reference genomes
`P 0, …, P (k - 1)` (the source's `P₁, …, P_k`), the graph `BG(A, P₁, …, P_k)` on the block
extremities `β × Bool`, given colour by colour: its edges of colour `c` are those of the adjacency
graph of the genome `c.elim A P` of colour `c`, which is `A` for red and `P i` for `some i`. Two
extremities may be joined by edges of several colours, one for each genome in which they are
adjacent.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1. -/
def incompleteBreakpointGraph {k : ℕ} (A : Genome β) (P : Fin k → Genome β) (c : Colour k) :
    SimpleGraph (β × Bool) :=
  adjGraph (c.elim A P)

/-- **Filtered blocks.** Every block occurs exactly once in the assembly `A` and at most once in
each reference genome, as after the filtering of blocks absent from the assembly and of repeated
blocks.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Sections 2.1 and 2.2.1. -/
def IsFiltered {k : ℕ} (A : Genome β) (P : Fin k → Genome β) : Prop :=
  A.ContainsEachOnce ∧ ∀ c, (P c).blocks.Nodup

/-- **Genome as an involution of the extremities.** `partner g v` is the other extremity of the
first adjacency of `g` that contains `v`, and `v` itself when no adjacency contains `v`. When every
block occurs at most once in `g`, it is an involution (`partner_involutive`) whose non-fixed points
pair up exactly into the edges of `adjGraph g` (`adj_iff_partner`): a genome in the model of
`IntermediateGenomes.breakpointGraph`.

Source: the genome model of `IntermediateGenomes` (an involution of the extremities), after the
circular breakpoint graph of P. Feijão, BMC Bioinformatics 16 (Suppl. 14) (2015) S3, Preliminaries.
-/
def partner [DecidableEq β] (g : Genome β) (v : β × Bool) : β × Bool :=
  match g.adjacencies.find? (fun e => decide (v ∈ e)) with
  | some e => Sym2.lift ⟨fun a b => if a = v then b else if b = v then a else v, fun a b => by
      by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha, hb]⟩ e
  | none => v

/-! ### Decidability -/

-- Adjacency in one colour is decidable.
instance [DecidableEq β] (g : Genome β) : DecidableRel (adjGraph g).Adj := fun _ _ => by
  dsimp only [adjGraph, SimpleGraph.fromRel]; infer_instance

-- Adjacency in each colour of the breakpoint graph is decidable.
instance [DecidableEq β] {k : ℕ} (A : Genome β) (P : Fin k → Genome β) (c : Colour k) :
    DecidableRel (incompleteBreakpointGraph A P c).Adj := by
  dsimp only [incompleteBreakpointGraph]; infer_instance

-- Whether a genome over a finite set of blocks has every block once is decidable.
instance [DecidableEq β] [Fintype β] (g : Genome β) : Decidable g.ContainsEachOnce := by
  dsimp only [Genome.ContainsEachOnce]; infer_instance

-- Whether a genome is circular is decidable.
instance (g : Genome β) : Decidable g.IsCircular := by
  dsimp only [Genome.IsCircular]; infer_instance

-- Whether the blocks are filtered is decidable for a finite set of blocks.
instance [DecidableEq β] [Fintype β] {k : ℕ} (A : Genome β) (P : Fin k → Genome β) :
    Decidable (IsFiltered A P) := by
  dsimp only [IsFiltered]; infer_instance

/-! ### Pairing consecutive extremities -/

section Pairs

variable {α : Type*}

-- The pairs of consecutive entries at positions `2i` and `2i + 1`.
private def pairs : List α → List (Sym2 α)
  | a :: b :: t => s(a, b) :: pairs t
  | _ => []

private theorem mem_of_mem_pairs : ∀ {p : List α} {e : Sym2 α}, e ∈ pairs p → ∀ a ∈ e, a ∈ p
  | a :: b :: t, e, he, x, hx => by
    simp only [pairs, List.mem_cons] at he
    rcases he with rfl | he
    · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_of_mem_pairs he x hx))
  | [], _, he, _, _ => by simp [pairs] at he
  | [_], _, he, _, _ => by simp [pairs] at he

private theorem eq_of_mem_pairs : ∀ {p : List α}, p.Nodup → ∀ {u v w : α},
    s(u, v) ∈ pairs p → s(u, w) ∈ pairs p → v = w
  | a :: b :: t, hp, u, v, w, hv, hw => by
    simp only [pairs, List.mem_cons] at hv hw
    simp only [List.nodup_cons, List.mem_cons, not_or] at hp
    obtain ⟨⟨hab, hat⟩, hbt, ht⟩ := hp
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact Sym2.congr_right.1 (hv.trans hw.symm)
    · have hu : u ∈ t := mem_of_mem_pairs hw u (Sym2.mem_mk_left _ _)
      rcases Sym2.eq_iff.1 hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hu hat
      · exact absurd hu hbt
    · have hu : u ∈ t := mem_of_mem_pairs hv u (Sym2.mem_mk_left _ _)
      rcases Sym2.eq_iff.1 hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hu hat
      · exact absurd hu hbt
    · exact eq_of_mem_pairs ht hv hw
  | [], _, _, _, _, hv, _ => by simp [pairs] at hv
  | [_], _, _, _, _, hv, _ => by simp [pairs] at hv

private theorem ne_of_mem_pairs : ∀ {p : List α}, p.Nodup → ∀ {u v : α},
    s(u, v) ∈ pairs p → u ≠ v
  | a :: b :: t, hp, u, v, hv => by
    simp only [pairs, List.mem_cons] at hv
    simp only [List.nodup_cons, List.mem_cons, not_or] at hp
    obtain ⟨⟨hab, hat⟩, hbt, ht⟩ := hp
    rcases hv with hv | hv
    · rcases Sym2.eq_iff.1 hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact Ne.symm hab
    · exact ne_of_mem_pairs ht hv
  | [], _, _, _, hv => by simp [pairs] at hv
  | [_], _, _, _, hv => by simp [pairs] at hv

private theorem exists_mem_pairs : ∀ {p : List α}, Even p.length → ∀ {u : α}, u ∈ p →
    ∃ v, s(u, v) ∈ pairs p
  | a :: b :: t, hp, u, hu => by
    simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | hu
    · exact ⟨b, by simp [pairs]⟩
    · exact ⟨a, by simp [pairs, Sym2.eq_swap]⟩
    · have ht : Even t.length := by
        simpa [List.length_cons, Nat.even_add_one, parity_simps] using hp
      obtain ⟨v, hv⟩ := exists_mem_pairs ht hu
      exact ⟨v, by simp [pairs, hv]⟩
  | [], _, _, hu => by simp at hu
  | [_], hp, _, _ => by simp at hp

private theorem pairs_append : ∀ {p : List α} (q : List α), Even p.length →
    pairs (p ++ q) = pairs p ++ pairs q
  | a :: b :: t, q, hp => by
    have ht : Even t.length := by
      simpa [List.length_cons, Nat.even_add_one, parity_simps] using hp
    simp [pairs, pairs_append q ht]
  | [], q, _ => by simp [pairs]
  | [_], _, hp => by simp at hp

end Pairs

-- The extremities of a list of signed blocks, in reading order.
private def ext (l : List (β × Bool)) : List (β × Bool) :=
  l.flatMap fun x => [leftEnd x, rightEnd x]

-- The extremities of a linear chromosome without its two ends, in reading order.
private def linPairs : List (β × Bool) → List (β × Bool)
  | x :: y :: t => rightEnd x :: leftEnd y :: linPairs (y :: t)
  | _ => []

-- The extremities of a chromosome that lie on its adjacencies, paired consecutively.
private def chainOf : Bool → List (β × Bool) → List (β × Bool)
  | _, [] => []
  | false, x :: t => linPairs (x :: t)
  | true, x :: t =>
    linPairs (x :: t) ++ [rightEnd ((x :: t).getLast (List.cons_ne_nil x t)), leftEnd x]

private theorem zipWith_tail : ∀ l : List (β × Bool),
    List.zipWith (fun x y => s(rightEnd x, leftEnd y)) l l.tail = pairs (linPairs l)
  | x :: y :: t => by
    simp only [List.tail_cons, List.zipWith_cons_cons, linPairs, pairs]
    rw [← zipWith_tail (y :: t)]
    rfl
  | [] => by simp [linPairs, pairs]
  | [_] => by simp [linPairs, pairs]

private theorem zipWith_append_singleton : ∀ (x z : β × Bool) (t : List (β × Bool)),
    List.zipWith (fun x y => s(rightEnd x, leftEnd y)) (x :: t) (t ++ [z]) =
      pairs (linPairs (x :: t) ++ [rightEnd ((x :: t).getLast (List.cons_ne_nil x t)), leftEnd z])
  | x, z, [] => by simp [linPairs, pairs]
  | x, z, y :: t => by
    rw [List.cons_append, List.zipWith_cons_cons, zipWith_append_singleton y z t]
    simp [linPairs, pairs, List.getLast_cons]

private theorem adjacencies_eq_pairs (ch : Chromosome β) :
    ch.adjacencies = pairs (chainOf ch.circular ch.blocks) := by
  obtain ⟨l, c⟩ := ch
  rcases l with _ | ⟨x, t⟩
  · cases c <;> simp [Chromosome.adjacencies, chainOf, pairs]
  · cases c
    · simpa [Chromosome.adjacencies, chainOf] using zipWith_tail (x :: t)
    · have h : (x :: t).rotate 1 = t ++ [x] := by
        rw [List.rotate_cons_succ, List.rotate_zero]
      simp only [Chromosome.adjacencies, chainOf, ↓reduceIte, h]
      exact zipWith_append_singleton x x t

private theorem length_linPairs : ∀ (x : β × Bool) (t : List (β × Bool)),
    (linPairs (x :: t)).length = 2 * t.length
  | _, [] => by simp [linPairs]
  | x, y :: t => by
    simp only [linPairs, List.length_cons, length_linPairs y t]
    ring

private theorem even_length_chainOf (c : Bool) (l : List (β × Bool)) :
    Even (chainOf c l).length := by
  rcases l with _ | ⟨x, t⟩
  · cases c <;> simp [chainOf]
  · cases c <;> simp [chainOf, length_linPairs, parity_simps]

private theorem ext_cons : ∀ (x : β × Bool) (t : List (β × Bool)),
    ext (x :: t) = leftEnd x ::
      (linPairs (x :: t) ++ [rightEnd ((x :: t).getLast (List.cons_ne_nil x t))])
  | x, [] => by simp [ext, linPairs]
  | x, y :: t => by
    have h := ext_cons y t
    simp only [ext, List.flatMap_cons] at h ⊢
    rw [h]
    simp [linPairs, List.getLast_cons]

private theorem mem_ext {l : List (β × Bool)} {v : β × Bool} :
    v ∈ ext l ↔ v.1 ∈ l.map Prod.fst := by
  simp only [ext, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl | rfl⟩ <;> exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hv⟩
    refine ⟨x, hx, ?_⟩
    obtain ⟨b, s⟩ := v
    obtain ⟨b', s'⟩ := x
    simp only at hv
    subst hv
    cases s <;> cases s' <;> simp [leftEnd, rightEnd]

private theorem nodup_ext : ∀ {l : List (β × Bool)}, (l.map Prod.fst).Nodup → (ext l).Nodup
  | [], _ => by simp [ext]
  | x :: t, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have ht := nodup_ext h.2
    simp only [ext, List.flatMap_cons] at ht ⊢
    rw [List.cons_append, List.cons_append, List.nil_append, List.nodup_cons, List.nodup_cons]
    have hx : ∀ v ∈ ext t, v.1 ≠ x.1 := fun v hv he => h.1 (he ▸ mem_ext.1 hv)
    refine ⟨?_, ?_, ht⟩
    · simp only [List.mem_cons, not_or]
      refine ⟨fun he => by simpa [leftEnd, rightEnd] using congrArg Prod.snd he,
        fun hv => hx _ hv rfl⟩
    · exact fun hv => hx _ hv rfl

private theorem chainOf_perm_ext (x : β × Bool) (t : List (β × Bool)) :
    (chainOf true (x :: t)).Perm (ext (x :: t)) := by
  rw [ext_cons]
  simp only [chainOf]
  rw [show ∀ (A : List (β × Bool)) (a b : β × Bool), A ++ [a, b] = (A ++ [a]) ++ [b] by simp]
  exact List.perm_append_singleton _ _

private theorem fst_mem_of_mem_chainOf {c : Bool} {l : List (β × Bool)} {v : β × Bool}
    (hv : v ∈ chainOf c l) : v.1 ∈ l.map Prod.fst := by
  rcases l with _ | ⟨x, t⟩
  · cases c <;> simp [chainOf] at hv
  · apply mem_ext.1
    cases c
    · rw [ext_cons]; simp only [chainOf] at hv; simp [hv]
    · exact (chainOf_perm_ext x t).subset hv

private theorem fst_mem_of_mem_ends {ch : Chromosome β} {v : β × Bool} (hv : v ∈ ch.ends) :
    v.1 ∈ ch.blocks.map Prod.fst := by
  obtain ⟨l, c⟩ := ch
  rcases l with _ | ⟨x, t⟩
  · cases c <;> simp [Chromosome.ends] at hv
  · cases c
    · apply mem_ext.1
      rw [ext_cons]
      simp only [Chromosome.ends, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp
    · simp [Chromosome.ends] at hv

private theorem nodup_chainOf {c : Bool} {l : List (β × Bool)} (h : (l.map Prod.fst).Nodup) :
    (chainOf c l).Nodup := by
  rcases l with _ | ⟨x, t⟩
  · cases c <;> simp [chainOf]
  · have he := nodup_ext h
    cases c
    · rw [ext_cons] at he
      simp only [chainOf]
      exact ((List.nodup_cons.1 he).2).sublist (List.sublist_append_left _ _)
    · exact (chainOf_perm_ext x t).nodup_iff.2 he

private theorem mem_chainOf {c : Bool} {l : List (β × Bool)} (h : (l.map Prod.fst).Nodup)
    {v : β × Bool} :
    v ∈ chainOf c l ↔ v.1 ∈ l.map Prod.fst ∧ v ∉ (Chromosome.mk l c).ends := by
  rcases l with _ | ⟨x, t⟩
  · cases c <;> simp [chainOf]
  · have he := nodup_ext h
    cases c
    · rw [ext_cons] at he
      obtain ⟨hx1, hlr⟩ := List.nodup_cons.1 he
      have hr : rightEnd ((x :: t).getLast (List.cons_ne_nil x t)) ∉ linPairs (x :: t) :=
        fun hv => (List.nodup_append.1 hlr).2.2 _ hv _ (List.mem_singleton_self _) rfl
      have hmem : v ∈ ext (x :: t) ↔ v.1 ∈ (x :: t).map Prod.fst := mem_ext
      rw [ext_cons] at hmem
      simp only [chainOf, Chromosome.ends, Bool.false_eq_true, ↓reduceIte, ← hmem,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
      constructor
      · intro hv
        refine ⟨Or.inr (Or.inl hv), ?_, ?_⟩
        · rintro rfl; exact hx1 (List.mem_append_left _ hv)
        · rintro rfl; exact hr hv
      · rintro ⟨hv | hv | hv, h1, h2⟩
        · exact absurd hv h1
        · exact hv
        · exact absurd hv h2
    · rw [(chainOf_perm_ext x t).mem_iff, mem_ext]
      simp [Chromosome.ends]

-- The extremities of a genome that lie on its adjacencies, paired consecutively.
private def chainList (g : Genome β) : List (β × Bool) :=
  g.flatMap fun ch => chainOf ch.circular ch.blocks

private theorem adjacencies_eq_pairs_chainList (g : Genome β) :
    g.adjacencies = pairs (chainList g) := by
  induction g with
  | nil => simp [Genome.adjacencies, chainList, pairs]
  | cons ch g ih =>
    simp only [Genome.adjacencies, chainList, List.flatMap_cons] at ih ⊢
    rw [pairs_append _ (even_length_chainOf _ _), ← ih, adjacencies_eq_pairs]

private theorem even_length_chainList (g : Genome β) : Even (chainList g).length := by
  induction g with
  | nil => simp [chainList]
  | cons ch g ih =>
    simp only [chainList, List.flatMap_cons, List.length_append] at ih ⊢
    exact (even_length_chainOf _ _).add ih

private theorem fst_mem_of_mem_chainList {g : Genome β} {v : β × Bool}
    (hv : v ∈ chainList g) : v.1 ∈ g.blocks := by
  simp only [chainList, List.mem_flatMap] at hv
  obtain ⟨ch, hch, hv⟩ := hv
  simp only [Genome.blocks, List.mem_flatMap]
  exact ⟨ch, hch, fst_mem_of_mem_chainOf hv⟩

private theorem fst_mem_of_mem_genome_ends {g : Genome β} {v : β × Bool} (hv : v ∈ g.ends) :
    v.1 ∈ g.blocks := by
  simp only [Genome.ends, List.mem_flatMap] at hv
  obtain ⟨ch, hch, hv⟩ := hv
  simp only [Genome.blocks, List.mem_flatMap]
  exact ⟨ch, hch, fst_mem_of_mem_ends hv⟩

private theorem nodup_chainList {g : Genome β} (hg : g.blocks.Nodup) : (chainList g).Nodup := by
  induction g with
  | nil => simp [chainList]
  | cons ch g ih =>
    simp only [Genome.blocks, List.flatMap_cons, List.nodup_append] at hg
    obtain ⟨h1, h2, h3⟩ := hg
    simp only [chainList, List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_chainOf h1, ih h2, fun a ha b hb hab => ?_⟩
    subst hab
    exact h3 _ (fst_mem_of_mem_chainOf ha) _ (fst_mem_of_mem_chainList hb) rfl

private theorem mem_chainList {g : Genome β} (hg : g.blocks.Nodup) {v : β × Bool} :
    v ∈ chainList g ↔ v.1 ∈ g.blocks ∧ v ∉ g.ends := by
  induction g with
  | nil => simp [chainList, Genome.blocks]
  | cons ch g ih =>
    simp only [Genome.blocks, List.flatMap_cons, List.nodup_append] at hg
    obtain ⟨h1, h2, h3⟩ := hg
    have hc := mem_chainOf (c := ch.circular) h1 (v := v)
    simp only [chainList, Genome.blocks, Genome.ends, List.flatMap_cons, List.mem_append,
      not_or] at ih ⊢
    specialize ih h2
    constructor
    · rintro (hv | hv)
      · obtain ⟨hb, he⟩ := hc.1 hv
        refine ⟨Or.inl hb, he, fun he' => h3 _ hb _ (fst_mem_of_mem_genome_ends he') rfl⟩
      · obtain ⟨hb, he⟩ := ih.1 hv
        refine ⟨Or.inr hb, fun he' => h3 _ (fst_mem_of_mem_ends he') _ hb rfl, he⟩
    · rintro ⟨hb | hb, he1, he2⟩
      · exact Or.inl (hc.2 ⟨hb, he1⟩)
      · exact Or.inr (ih.2 ⟨hb, he2⟩)

/-! ### Matchings of one colour -/

/-- **Edges of one colour.** Two extremities are adjacent in `adjGraph g` exactly when they are
distinct and form an adjacency of `g`.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1. -/
theorem adjGraph_adj {g : Genome β} {u v : β × Bool} :
    (adjGraph g).Adj u v ↔ u ≠ v ∧ s(u, v) ∈ g.adjacencies := by
  rw [adjGraph, fromRel_adj, Sym2.eq_swap (a := v), or_self]

/-- **At most one edge of a colour at each vertex.** If every block occurs at most once in `g`,
every extremity has at most one neighbour in `adjGraph g`.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1, property (i). -/
theorem neighborSet_subsingleton {g : Genome β} (hg : g.blocks.Nodup) (v : β × Bool) :
    ((adjGraph g).neighborSet v).Subsingleton := by
  intro u hu w hw
  rw [mem_neighborSet, adjGraph_adj, adjacencies_eq_pairs_chainList] at hu hw
  exact eq_of_mem_pairs (nodup_chainList hg) hu.2 hw.2

/-- **Extremities on an edge of one colour.** If every block occurs at most once in `g`, an
extremity lies on an edge of `adjGraph g` exactly when its block occurs in `g` and it is not an end
of a linear chromosome of `g`.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1. -/
theorem mem_support_adjGraph_iff {g : Genome β} (hg : g.blocks.Nodup) {v : β × Bool} :
    v ∈ (adjGraph g).support ↔ v.1 ∈ g.blocks ∧ v ∉ g.ends := by
  rw [mem_support, ← mem_chainList hg]
  constructor
  · rintro ⟨w, hw⟩
    rw [adjGraph_adj, adjacencies_eq_pairs_chainList] at hw
    exact mem_of_mem_pairs hw.2 v (Sym2.mem_mk_left _ _)
  · intro hv
    obtain ⟨w, hw⟩ := exists_mem_pairs (even_length_chainList g) hv
    exact ⟨w, adjGraph_adj.2 ⟨ne_of_mem_pairs (nodup_chainList hg) hw,
      (adjacencies_eq_pairs_chainList g) ▸ hw⟩⟩

/-- **The edges of one colour form a matching.** If every block occurs at most once in `g`, the
edges of `adjGraph g`, with the extremities they cover, form a matching.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1, property (i). -/
theorem isMatching_induce_support {g : Genome β} (hg : g.blocks.Nodup) :
    ((⊤ : (adjGraph g).Subgraph).induce (adjGraph g).support).IsMatching := by
  intro v hv
  obtain ⟨w, hw⟩ := (mem_support _).1 hv
  refine ⟨w, ⟨hv, (mem_support _).2 ⟨v, hw.symm⟩, Subgraph.top_adj.2 hw⟩, ?_⟩
  rintro y ⟨-, -, hy⟩
  exact neighborSet_subsingleton hg v (Subgraph.top_adj.1 hy) hw

/-- **Covered extremities of a genome with every block once.** If every block occurs exactly once in
`g`, the extremities on an edge of `adjGraph g` are exactly those that are not ends of linear
chromosomes of `g`.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1. -/
theorem support_adjGraph {g : Genome β} (hg : g.ContainsEachOnce) :
    (adjGraph g).support = {v | v ∉ g.ends} := by
  ext v
  rw [mem_support_adjGraph_iff hg.1, Set.mem_ofPred_eq]
  exact and_iff_right (hg.2 v.1)

/-- **The red edges of a complete genome.** If every block occurs exactly once in `g`, the edges of
`adjGraph g` form a matching covering all extremities except the two ends of each nonempty linear
chromosome, and those ends lie on no edge.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1 (the red edges of a
complete target genome as a matching). -/
theorem isMatching_of_containsEachOnce {g : Genome β} (hg : g.ContainsEachOnce) :
    ((⊤ : (adjGraph g).Subgraph).induce {v | v ∉ g.ends}).IsMatching ∧
      ∀ v ∈ g.ends, ∀ w, ¬ (adjGraph g).Adj v w := by
  refine ⟨?_, fun v hv w hw => ?_⟩
  · rw [← support_adjGraph hg]
    exact isMatching_induce_support hg.1
  · have h := (mem_support _).2 ⟨w, hw⟩
    rw [support_adjGraph hg] at h
    exact h hv

/-- **A circular genome has no ends.** Every chromosome of a circular genome is circular, so none
has ends.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1. -/
theorem ends_eq_nil_of_isCircular {g : Genome β} (hc : g.IsCircular) : g.ends = [] := by
  simp only [Genome.ends, List.flatMap_eq_nil_iff]
  intro ch hch
  obtain ⟨l, c⟩ := ch
  have : c = true := hc _ hch
  subst this
  simp [Chromosome.ends]

/-- **The red edges of a complete circular genome form a perfect matching.** If every block occurs
exactly once in `g` and every chromosome of `g` is circular, the edges of `adjGraph g` form a
perfect matching of all block extremities.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Sections 2.2.1 and 2.2.4 (the
adjacencies of the target genome define a perfect matching). -/
theorem isPerfectMatching_top {g : Genome β} (hg : g.ContainsEachOnce) (hc : g.IsCircular) :
    (⊤ : (adjGraph g).Subgraph).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  have hv : v ∈ (adjGraph g).support := by
    rw [support_adjGraph hg, ends_eq_nil_of_isCircular hc]; simp
  obtain ⟨w, hw⟩ := (mem_support _).1 hv
  exact ⟨w, Subgraph.top_adj.2 hw, fun y hy =>
    neighborSet_subsingleton hg.1 v (Subgraph.top_adj.1 hy) hw⟩

/-! ### Properties of the breakpoint graph -/

/-- **At most one edge of each colour.** For filtered blocks, every vertex of the incomplete
multi-colour breakpoint graph has at most one incident edge of each colour.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1, property (i). -/
theorem incompleteBreakpointGraph_neighborSet_subsingleton {k : ℕ} {A : Genome β}
    {P : Fin k → Genome β} (h : IsFiltered A P) (c : Colour k) (v : β × Bool) :
    ((incompleteBreakpointGraph A P c).neighborSet v).Subsingleton := by
  cases c with
  | none => exact neighborSet_subsingleton h.1.1 v
  | some c => exact neighborSet_subsingleton (h.2 c) v

/-- **Vertices without a red edge.** For filtered blocks, a vertex of the incomplete multi-colour
breakpoint graph has no red edge exactly when it is an end of a contig of the assembly.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.1 (the adjacencies of
the target genome at the ends of contigs are missing). -/
theorem forall_not_adj_red_iff {k : ℕ} {A : Genome β} {P : Fin k → Genome β}
    (h : IsFiltered A P) (v : β × Bool) :
    (∀ w, ¬ (incompleteBreakpointGraph A P none).Adj v w) ↔ v ∈ A.ends := by
  have := support_adjGraph h.1
  rw [Set.ext_iff] at this
  have hv := this v
  rw [mem_support, Set.mem_ofPred_eq] at hv
  change (∀ w, ¬ (adjGraph A).Adj v w) ↔ _
  rw [← not_exists, hv, not_not]

/-! ### Completing the red matching -/

/-- **Added red edges join contig ends.** Let every block occur exactly once in the assembly `A`,
and let `T` be a graph with at most one edge at each vertex that contains the red edges of `A`.
Every edge of `T` that is not a red edge of `A` joins two ends of contigs of `A`.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.4. -/
theorem support_sdiff_subset {A : Genome β} (hA : A.ContainsEachOnce)
    {T : SimpleGraph (β × Bool)} (hT : ∀ v, (T.neighborSet v).Subsingleton)
    (hle : adjGraph A ≤ T) : (T \ adjGraph A).support ⊆ {v | v ∈ A.ends} := by
  intro v hv'
  obtain ⟨u, hu⟩ := (mem_support _).1 hv'
  rw [sdiff_adj] at hu
  by_contra hv
  have hs : v ∈ (adjGraph A).support := by rw [support_adjGraph hA]; exact hv
  obtain ⟨w, hw⟩ := (mem_support _).1 hs
  exact hu.2 (hT v hu.1 (hle hw) ▸ hw)

/-- **Completing the red matching on contig ends.** If every block occurs at most once in `A` and
`M` has at most one edge at each vertex and only edges between ends of contigs of `A`, then the red
edges of `A` together with those of `M` have at most one edge at each vertex.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.4 (the new adjacencies
are chosen among the vertices with no red edge and added to the known ones). -/
theorem neighborSet_subsingleton_sup {A : Genome β} (hA : A.blocks.Nodup)
    {M : SimpleGraph (β × Bool)} (hM : ∀ v, (M.neighborSet v).Subsingleton)
    (hMs : M.support ⊆ {v | v ∈ A.ends}) (v : β × Bool) :
    ((adjGraph A ⊔ M).neighborSet v).Subsingleton := by
  have hout : ∀ {u w}, M.Adj v u → ¬ (adjGraph A).Adj v w := fun hu hw =>
    ((mem_support_adjGraph_iff hA).1 ((mem_support _).2 ⟨_, hw⟩)).2
      (hMs ((mem_support _).2 ⟨_, hu⟩))
  rintro u (hu | hu) w (hw | hw)
  · exact neighborSet_subsingleton hA v hu hw
  · exact absurd hu (hout hw)
  · exact absurd hw (hout hu)
  · exact hM v hu hw

/-- **Perfect completions of the red matching.** Let every block occur exactly once in the assembly
`A`, and let the graph `T` contain the red edges of `A`. Then `T` is a perfect matching of the block
extremities exactly when its other edges, those of `T \ adjGraph A`, lie between ends of contigs of
`A` and form a perfect matching of these ends.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2.4 (the vertices with a
red edge are removed before computing a perfect matching, and their edges are added back
afterwards). -/
theorem isPerfectMatching_top_iff {A : Genome β} (hA : A.ContainsEachOnce)
    {T : SimpleGraph (β × Bool)} (hle : adjGraph A ≤ T) :
    (⊤ : T.Subgraph).IsPerfectMatching ↔ (T \ adjGraph A).support ⊆ {v | v ∈ A.ends} ∧
      ((⊤ : (T \ adjGraph A).Subgraph).induce {v | v ∈ A.ends}).IsMatching := by
  have hend : ∀ {v w}, v ∈ A.ends → ¬ (adjGraph A).Adj v w := fun hv hw =>
    (Set.ext_iff.1 (support_adjGraph hA) _ |>.1 ((mem_support _).2 ⟨_, hw⟩)) hv
  rw [Subgraph.isPerfectMatching_iff]
  constructor
  · intro hT
    have hT' : ∀ v, (T.neighborSet v).Subsingleton := fun v u hu w hw =>
      (hT v).unique (Subgraph.top_adj.2 hu) (Subgraph.top_adj.2 hw)
    have hsub := support_sdiff_subset hA hT' hle
    refine ⟨hsub, fun v hv => ?_⟩
    obtain ⟨w, hw, -⟩ := hT v
    have hw' : (T \ adjGraph A).Adj v w := (sdiff_adj _ _ _ _).2 ⟨Subgraph.top_adj.1 hw, hend hv⟩
    refine ⟨w, ⟨hv, hsub ((mem_support _).2 ⟨v, hw'.symm⟩), Subgraph.top_adj.2 hw'⟩, ?_⟩
    rintro y ⟨-, -, hy⟩
    exact hT' v ((sdiff_adj _ _ _ _).1 (Subgraph.top_adj.1 hy)).1 (Subgraph.top_adj.1 hw)
  · rintro ⟨hsub, hM⟩ v
    by_cases hv : v ∈ A.ends
    · obtain ⟨w, ⟨-, hw, hvw⟩, hu⟩ := hM hv
      have hvw' := Subgraph.top_adj.1 hvw
      refine ⟨w, Subgraph.top_adj.2 ((sdiff_adj _ _ _ _).1 hvw').1, fun y hy => ?_⟩
      have hy' : (T \ adjGraph A).Adj v y :=
        (sdiff_adj _ _ _ _).2 ⟨Subgraph.top_adj.1 hy, hend hv⟩
      exact hu y ⟨hv, hsub ((mem_support _).2 ⟨v, hy'.symm⟩), Subgraph.top_adj.2 hy'⟩
    · have hs : v ∈ (adjGraph A).support := by rw [support_adjGraph hA]; exact hv
      obtain ⟨w, hw⟩ := (mem_support _).1 hs
      refine ⟨w, Subgraph.top_adj.2 (hle hw), fun y hy => ?_⟩
      by_cases hAy : (adjGraph A).Adj v y
      · exact neighborSet_subsingleton hA.1 v hAy hw
      · exact absurd (hsub ((mem_support _).2
          ⟨y, (sdiff_adj _ _ _ _).2 ⟨Subgraph.top_adj.1 hy, hAy⟩⟩)) hv

/-- **Recovering a circular target genome.** If every block occurs exactly once in the assembly `A`
and in the target genome `T`, every chromosome of `T` is circular, and every adjacency of `A` is one
of `T`, then the adjacencies of `T` missing from `A` lie between ends of contigs of `A` and form a
perfect matching of these ends.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Sections 2.2.1 and 2.2.4. -/
theorem isMatching_sdiff_of_isCircular {A T : Genome β} (hA : A.ContainsEachOnce)
    (hT : T.ContainsEachOnce) (hc : T.IsCircular) (hle : adjGraph A ≤ adjGraph T) :
    (adjGraph T \ adjGraph A).support ⊆ {v | v ∈ A.ends} ∧
      ((⊤ : (adjGraph T \ adjGraph A).Subgraph).induce {v | v ∈ A.ends}).IsMatching :=
  (isPerfectMatching_top_iff hA hle).1 (isPerfectMatching_top hT hc)

/-! ### Genomes as involutions -/

section Partner

variable [DecidableEq β]

private theorem partner_eq_of_mem {g : Genome β} (hg : g.blocks.Nodup) {u w : β × Bool}
    (h : s(u, w) ∈ g.adjacencies) : partner g u = w := by
  unfold partner
  cases hf : g.adjacencies.find? (fun e => decide (u ∈ e)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf _ h)
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hue := List.find?_some hf
    simp only [decide_eq_true_eq] at hue
    obtain ⟨w', rfl⟩ := Sym2.mem_iff_exists.1 hue
    rw [adjacencies_eq_pairs_chainList] at he h
    have := eq_of_mem_pairs (nodup_chainList hg) he h
    subst this
    simp

private theorem partner_eq_self {g : Genome β} {u : β × Bool}
    (h : ∀ w, s(u, w) ∉ g.adjacencies) : partner g u = u := by
  unfold partner
  cases hf : g.adjacencies.find? (fun e => decide (u ∈ e)) with
  | none => rfl
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hue := List.find?_some hf
    simp only [decide_eq_true_eq] at hue
    obtain ⟨w', rfl⟩ := Sym2.mem_iff_exists.1 hue
    exact absurd he (h w')

/-- **Edges of one colour through the partner map.** If every block occurs at most once in `g`, two
extremities `u` and `v` are adjacent in `adjGraph g` exactly when `u ≠ v` and `partner g u = v`.

Source: the genome model of `IntermediateGenomes` (an involution of the extremities), after the
circular breakpoint graph of P. Feijão, BMC Bioinformatics 16 (Suppl. 14) (2015) S3, Preliminaries.
-/
theorem adj_iff_partner {g : Genome β} (hg : g.blocks.Nodup) {u v : β × Bool} :
    (adjGraph g).Adj u v ↔ u ≠ v ∧ partner g u = v := by
  rw [adjGraph_adj]
  constructor
  · rintro ⟨huv, h⟩
    exact ⟨huv, partner_eq_of_mem hg h⟩
  · rintro ⟨huv, rfl⟩
    by_cases h : ∃ w, s(u, w) ∈ g.adjacencies
    · obtain ⟨w, hw⟩ := h
      rw [partner_eq_of_mem hg hw]
      rw [partner_eq_of_mem hg hw] at huv
      exact ⟨huv, hw⟩
    · exact absurd (partner_eq_self fun w hw => h ⟨w, hw⟩).symm huv

/-- **The partner map is an involution.** If every block occurs at most once in `g`, then
`partner g` is an involution.

Source: the genome model of `IntermediateGenomes` (an involution of the extremities), after the
circular breakpoint graph of P. Feijão, BMC Bioinformatics 16 (Suppl. 14) (2015) S3, Preliminaries.
-/
theorem partner_involutive {g : Genome β} (hg : g.blocks.Nodup) :
    Function.Involutive (partner g) := by
  intro u
  by_cases h : partner g u = u
  · rw [h, h]
  · have hadj : (adjGraph g).Adj u (partner g u) := (adj_iff_partner hg).2 ⟨Ne.symm h, rfl⟩
    exact ((adj_iff_partner hg).1 hadj.symm).2

/-- **Two colours give the classical breakpoint graph.** For genomes `A` and `P` in which every
block occurs at most once, the union of their adjacency graphs is the breakpoint graph
`IntermediateGenomes.breakpointGraph (partner A) (partner P)` of the two genomes as involutions, an
adjacency common to `A` and `P` giving one edge.

Source: M. Kolmogorov, B. Raney, B. Paten and S. Pham, "Ragout—a reference-assisted assembly tool
for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, Section 2.2 (breakpoint graphs had
been defined for complete genomes only), and the breakpoint graph of P. Feijão, BMC Bioinformatics
16 (Suppl. 14) (2015) S3, Preliminaries. -/
theorem sup_adjGraph_eq_breakpointGraph {A P : Genome β} (hA : A.blocks.Nodup)
    (hP : P.blocks.Nodup) :
    adjGraph A ⊔ adjGraph P =
      IntermediateGenomes.breakpointGraph (partner A) (partner P) := by
  ext u v
  rw [sup_adj, IntermediateGenomes.breakpointGraph, fromRel_adj, adj_iff_partner hA,
    adj_iff_partner hP]
  have hX := partner_involutive hA
  have hY := partner_involutive hP
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨h, Or.inl (Or.inl h')⟩
    · exact ⟨h, Or.inl (Or.inr h')⟩
  · rintro ⟨h, (h' | h') | (h' | h')⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact Or.inl ⟨h, by rw [← h', hX]⟩
    · exact Or.inr ⟨h, by rw [← h', hY]⟩

end Partner

end Domains.Biology.ComputationalBiology.IncompleteBreakpointGraph
