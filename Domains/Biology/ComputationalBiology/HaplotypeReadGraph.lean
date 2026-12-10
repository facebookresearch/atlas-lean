/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.SourceSinkPathCover

/-!
# Read graph and minimal path cover of explaining haplotypes

Aligned reads from a population of haplotypes of common length `n` determine a read graph: a
directed acyclic graph with a source, a sink and one vertex per irredundant read. This file
formalizes the read graph of Eriksson et al. and proves its main properties.

## Main definitions

* `AlignedRead`: a start position and a string; `AlignedRead.letterAt`, `AlignedRead.stop`.
* `AlignedRead.Overlaps`, `AlignedRead.AgreesWith`, `AlignedRead.Precedes`,
  `AlignedRead.IsRedundantIn`, `irredundantReads`, `IsValidReadSet`.
* `ReadVertex`, `precedenceGraph`, `readGraph`: the read graph `G_R`.
* `ContainsRead`, `IsCompletelyConsistent`, `IsExplainingSet`, `minExplainingSetSize`.
* `readReachability`: the path relation between irredundant reads.

## Main results

* `existsUnique_containsRead_of_isPathBetween`: for every haplotype length, every path of the
  read graph from the source to the sink determines exactly one haplotype containing all of its
  reads.
* `isExplainingSet_iff_forall_read` and `isExplainingSet_iff_forall_vertex`: for a valid read
  set, the completely consistent haplotypes explain the reads if and only if every read vertex
  (for a nonempty read set, every vertex) lies on a path from the source to the sink.
* `minExplainingSetSize_eq_minSTPathCoverSize`: for a valid read set in which every vertex lies
  on such a path, a smallest explaining set of completely consistent haplotypes has as many
  haplotypes as a smallest cover of the read graph by paths from the source to the sink.
* `isGreatest_card_readAntichain` and `isLeast_card_readChainCover` (Dilworth): that number is
  the largest number of irredundant reads no two of which are joined by a path, and the least
  number of chains covering the irredundant reads.
* `minExplainingSetSize_add_matchingNum`: that number plus the matching number of the
  associated bipartite graph (the bipartite double cover `doubleCover` of `readReachability`)
  equals the number of irredundant reads.

## Conventions

Positions are numbered from `0`, so the genome positions `1, …, n` of the source are
`0, …, n - 1` here, and a read `r` covers `r.start, …, r.stop - 1`. A haplotype is a function
`Fin n → α`; it contains a read when it agrees with the read at every covered position `p < n`
(an occurrence at the aligned position). The read-to-read arcs of the read graph are the
transitive reduction of `AlignedRead.Precedes` on irredundant reads. A haplotype is completely
consistent when it contains every read on some path of the read graph from the source to the
sink. A read set is valid for `n` when every read is nonempty and ends at most at `n`.

## References

* N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
  R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing",
  PLoS Computational Biology 4(5) (2008) e1000074: Results, section "Haplotype
  reconstruction" (aligned reads, Definition (Read graph), the Proposition, explaining sets,
  covers and the statement headed "Dilworth's Theorem"), and Methods, section "Proof of
  Dilworth's Theorem".
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeReadGraph

open Digraph MathlibExt.Combinatorics.Digraph.PathCoverWanted MathlibExt.Combinatorics.Matching
open MathlibExt.Combinatorics.SimpleGraph.PathCoverGeneralWanted (doubleCover)

variable {α : Type*}

/-- **Aligned read.** An aligned read consists of a start position `start : ℕ` in the genome and
a string `seq : List α`; it carries the letter `seq[i]` at position `start + i`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(each aligned read consists of a start position in the genome and a string). -/
structure AlignedRead (α : Type*) where
  /-- The start position of the read. -/
  start : ℕ
  /-- The letters of the read. -/
  seq : List α
deriving DecidableEq

namespace AlignedRead

/-- **End of an aligned read.** For an aligned read `r`, `r.stop = r.start + r.seq.length` is the
first position after the positions covered by `r`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(reads ending at position `n`). -/
def stop (r : AlignedRead α) : ℕ := r.start + r.seq.length

/-- **Letter of an aligned read at a position.** For an aligned read `r` and a position `p`,
`r.letterAt p` is `r.seq[p - r.start]?` when `r.start ≤ p` and `none` otherwise.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(positions in the genome to which a read is aligned). -/
def letterAt (r : AlignedRead α) (p : ℕ) : Option α :=
  if r.start ≤ p then r.seq[p - r.start]? else none

/-- **Overlapping reads.** For aligned reads `r`, `r'`, `r.Overlaps r'` is the inequality
`max r.start r'.start < min r.stop r'.stop`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(two reads overlap if there are positions to which they are both aligned). -/
abbrev Overlaps (r r' : AlignedRead α) : Prop :=
  max r.start r'.start < min r.stop r'.stop

/-- **Reads agreeing on their overlap.** For aligned reads `r`, `r'`, `r.AgreesWith r'` says that
for every position `p < r.stop` at which both `r.letterAt p` and `r'.letterAt p` are `some`,
`r.letterAt p = r'.letterAt p`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(two reads agree on their overlap if they agree at all of these positions). -/
abbrev AgreesWith (r r' : AlignedRead α) : Prop :=
  ∀ p < r.stop, (r.letterAt p).isSome → (r'.letterAt p).isSome → r.letterAt p = r'.letterAt p

/-- **Read preceding another read.** For aligned reads `r₁`, `r₂`, `r₁.Precedes r₂` says that
`r₁.start < r₂.start`, that `r₁` and `r₂` overlap and that `r₁` agrees with `r₂` on their
overlap.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph), first and second conditions on edges. -/
abbrev Precedes (r₁ r₂ : AlignedRead α) : Prop :=
  r₁.start < r₂.start ∧ r₁.Overlaps r₂ ∧ r₁.AgreesWith r₂

/-- **Redundant read.** For a finite set `R` of aligned reads and an aligned read `r`,
`r.IsRedundantIn R` says that some read `r' ∈ R` with `r' ≠ r` covers every position of `r`
(`r'.start ≤ r.start` and `r.stop ≤ r'.stop`) and `r` agrees with `r'` on their overlap.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph) (a read is redundant if another read overlaps it completely and the
two reads agree on their overlap). -/
abbrev IsRedundantIn (R : Finset (AlignedRead α)) (r : AlignedRead α) : Prop :=
  ∃ r' ∈ R, r' ≠ r ∧ r'.start ≤ r.start ∧ r.stop ≤ r'.stop ∧ r.AgreesWith r'

end AlignedRead

open AlignedRead

/-- **Irredundant reads.** For a finite set `R` of aligned reads, `irredundantReads R` is the set
of reads `r ∈ R` that are not redundant in `R`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph) (the set `R_irred`). -/
def irredundantReads [DecidableEq α] (R : Finset (AlignedRead α)) : Finset (AlignedRead α) :=
  R.filter fun r => ¬ r.IsRedundantIn R

/-- **Irredundant read type.** For a finite set `R` of aligned reads, `IrredundantRead R` is the
subtype of reads in `irredundantReads R`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph) (one vertex for every irredundant read). -/
abbrev IrredundantRead [DecidableEq α] (R : Finset (AlignedRead α)) : Type _ :=
  {r // r ∈ irredundantReads R}

/-- **Valid read set.** A finite set `R` of aligned reads is valid for the haplotype length `n`
when every read `r ∈ R` has a nonempty string and `r.stop ≤ n`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(reads aligned to haplotypes of common length `n`). -/
abbrev IsValidReadSet (n : ℕ) (R : Finset (AlignedRead α)) : Prop :=
  ∀ r ∈ R, r.seq ≠ [] ∧ r.stop ≤ n

/-- **Vertices of a read graph.** `ReadVertex ρ` has a source vertex `source`, a sink vertex
`sink` and one vertex `read r` for each `r : ρ`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph) (vertices `{R_irred, s, t}`). -/
inductive ReadVertex (ρ : Type*) where
  /-- The source `s`. -/
  | source : ReadVertex ρ
  /-- The vertex of a read. -/
  | read (r : ρ) : ReadVertex ρ
  /-- The sink `t`. -/
  | sink : ReadVertex ρ
deriving DecidableEq

/-- **Finitely many read-graph vertices.** For a finite type `ρ` with decidable equality,
`ReadVertex ρ` is finite, with elements `source`, `sink` and `read r` for `r : ρ`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Methods, section "Proof of Dilworth's Theorem"
(the read graph has finitely many vertices). -/
instance ReadVertex.instFintype {ρ : Type*} [Fintype ρ] [DecidableEq ρ] :
    Fintype (ReadVertex ρ) :=
  ⟨insert .source (insert .sink (Finset.univ.map ⟨ReadVertex.read, fun _ _ h => by
    cases h; rfl⟩)), fun x => by
    cases x with
    | source => exact Finset.mem_insert_self _ _
    | read r => exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_map_of_mem _ (Finset.mem_univ r)))
    | sink => exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩

/-- **Precedence digraph on irredundant reads.** For a finite set `R` of aligned reads,
`precedenceGraph R` is the digraph on `IrredundantRead R` with an arc `a → b` exactly when
`a.1.Precedes b.1`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph), first and second conditions on edges. -/
def precedenceGraph [DecidableEq α] (R : Finset (AlignedRead α)) : Digraph (IrredundantRead R)
    where
  Adj a b := a.1.Precedes b.1

/-- **Read graph.** For a finite set `R` of aligned reads and a haplotype length `n`,
`readGraph R n` is the digraph on `ReadVertex (IrredundantRead R)` whose arcs are
`source → read r` when `r.1.start = 0`, `read r → sink` when `r.1.stop = n`, and
`read a → read b` when `(precedenceGraph R).transReduction` has the arc `a → b`; there are no
other arcs.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph). -/
def readGraph [DecidableEq α] (R : Finset (AlignedRead α)) (n : ℕ) :
    Digraph (ReadVertex (IrredundantRead R)) where
  Adj x y := match x, y with
    | .source, .read r => r.1.start = 0
    | .read r, .sink => r.1.stop = n
    | .read a, .read b => (precedenceGraph R).transReduction.Adj a b
    | _, _ => False

/-- **Haplotype containing a read.** A haplotype `h : Fin n → α` contains an aligned read `r`
when `r.letterAt p = some (h p)` for every `p : Fin n` at which `r.letterAt p` is `some`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(a read obtained as a substring of a haplotype). -/
abbrev ContainsRead {n : ℕ} (h : Fin n → α) (r : AlignedRead α) : Prop :=
  ∀ p : Fin n, (r.letterAt p).isSome → r.letterAt p = some (h p)

/-- **Completely consistent haplotype.** For a finite set `R` of aligned reads, a haplotype
`h : Fin n → α` is completely consistent with `R` when some path `p` of `readGraph R n` from
`source` to `sink` has `ContainsRead h r.1` for every vertex `read r` of `p`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(a path in the read graph from the source to the sink corresponds to a completely consistent
haplotype). -/
def IsCompletelyConsistent [DecidableEq α] (R : Finset (AlignedRead α)) (n : ℕ)
    (h : Fin n → α) : Prop :=
  ∃ p, (readGraph R n).IsPathBetween .source .sink p ∧
    ∀ r, ReadVertex.read r ∈ p → ContainsRead h r.1

/-- **Explaining set of haplotypes.** A set `H` of haplotypes `Fin n → α` explains a finite set
`R` of aligned reads when every read `r ∈ R` is contained (`ContainsRead`) in some `h ∈ H`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(explaining sets). -/
def IsExplainingSet {n : ℕ} (H : Set (Fin n → α)) (R : Finset (AlignedRead α)) : Prop :=
  ∀ r ∈ R, ∃ h ∈ H, ContainsRead h r

/-- **Size of a smallest explaining set of consistent haplotypes.** For a finite set `R` of
aligned reads and a haplotype length `n`, `minExplainingSetSize R n` is the least cardinality
of a finite set of completely consistent haplotypes explaining `R`, as `sInf` of a set of
natural numbers (`0` when there is no such set).

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(a minimal explaining set of completely consistent haplotypes). -/
noncomputable def minExplainingSetSize [DecidableEq α] (R : Finset (AlignedRead α)) (n : ℕ) :
    ℕ :=
  sInf {k | ∃ H : Finset (Fin n → α), (∀ h ∈ H, IsCompletelyConsistent R n h) ∧
    IsExplainingSet (H : Set (Fin n → α)) R ∧ H.card = k}

/-- **Path relation between irredundant reads.** For a finite set `R` of aligned reads and a
haplotype length `n`, `readReachability R n` is the digraph on `IrredundantRead R` with an arc
`a → b` exactly when `readGraph R n` has a walk of positive length from `read a` to `read b`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Methods, section "Proof of Dilworth's Theorem"
(an edge between `r` and `s` if there is a path from `r` to `s` in the read graph). -/
def readReachability [DecidableEq α] (R : Finset (AlignedRead α)) (n : ℕ) :
    Digraph (IrredundantRead R) where
  Adj a b := Relation.TransGen (readGraph R n).Adj (.read a) (.read b)

/-! ### Reads -/

section Reads

private theorem isSome_letterAt_iff (r : AlignedRead α) (p : ℕ) :
    (r.letterAt p).isSome ↔ r.start ≤ p ∧ p < r.stop := by
  unfold letterAt stop
  split_ifs with h
  · constructor
    · intro hs
      refine ⟨h, ?_⟩
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hs
      simp at hs
    · rintro ⟨-, hp⟩
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    intro h'
    exact absurd h' h

private theorem start_lt_stop {r : AlignedRead α} (hr : r.seq ≠ []) : r.start < r.stop := by
  unfold stop
  have := List.length_pos_iff.mpr hr
  omega

private theorem agreesWith_iff {r r' : AlignedRead α} :
    r.AgreesWith r' ↔ ∀ p, (r.letterAt p).isSome → (r'.letterAt p).isSome →
      r.letterAt p = r'.letterAt p :=
  ⟨fun h p h1 h2 => h p ((isSome_letterAt_iff r p).mp h1).2 h1 h2, fun h p _ => h p⟩

private theorem agreesWith_symm {r r' : AlignedRead α} (h : r.AgreesWith r') :
    r'.AgreesWith r := by
  rw [agreesWith_iff] at h ⊢
  exact fun p h1 h2 => (h p h2 h1).symm

private theorem agreesWith_refl (r : AlignedRead α) : r.AgreesWith r :=
  fun _ _ _ _ => rfl

private theorem agreesWith_trans_of_covers {r r' r'' : AlignedRead α}
    (h1 : r'.start ≤ r.start) (h2 : r.stop ≤ r'.stop) (h : r.AgreesWith r')
    (h' : r'.AgreesWith r'') :
    r.AgreesWith r'' := by
  rw [agreesWith_iff] at h h' ⊢
  intro p hp hp''
  have hp' : (r'.letterAt p).isSome := by
    rw [isSome_letterAt_iff] at hp ⊢
    omega
  exact (h p hp hp').trans (h' p hp' hp'')

private theorem eq_of_agreesWith {r r' : AlignedRead α} (hs : r.start = r'.start)
    (hl : r.seq.length = r'.seq.length) (h : r.AgreesWith r') : r = r' := by
  rw [agreesWith_iff] at h
  obtain ⟨s, l⟩ := r
  obtain ⟨s', l'⟩ := r'
  simp only at hs hl
  subst hs
  congr 1
  refine List.ext_getElem hl fun i h₁ h₂ => ?_
  have hi := h (s + i) (by rw [isSome_letterAt_iff]; simp [stop]; omega)
    (by rw [isSome_letterAt_iff]; simp [stop]; omega)
  simp only [letterAt, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left] at hi
  rw [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] at hi
  exact Option.some.inj hi

private theorem containsRead_of_cover {n : ℕ} {h : Fin n → α} {r r' : AlignedRead α}
    (h1 : r'.start ≤ r.start) (h2 : r.stop ≤ r'.stop) (hag : r.AgreesWith r')
    (hc : ContainsRead h r') : ContainsRead h r := by
  intro p hp
  rw [agreesWith_iff] at hag
  have hp' : (r'.letterAt p).isSome := by
    rw [isSome_letterAt_iff] at hp ⊢
    omega
  rw [hag p hp hp', hc p hp']

private theorem agreesWith_of_containsRead {n : ℕ} {h : Fin n → α} {r r' : AlignedRead α}
    (hn : r.stop ≤ n) (hc : ContainsRead h r) (hc' : ContainsRead h r') : r.AgreesWith r' := by
  intro p hp h1 h2
  have e1 := hc ⟨p, by omega⟩ h1
  have e2 := hc' ⟨p, by omega⟩ h2
  exact e1.trans e2.symm

end Reads

/-! ### Irredundant reads -/

section Irredundant

variable [DecidableEq α] {R : Finset (AlignedRead α)} {n : ℕ}

private theorem mem_of_mem_irredundantReads {r : AlignedRead α} (h : r ∈ irredundantReads R) :
    r ∈ R :=
  (Finset.mem_filter.mp h).1

private theorem not_isRedundantIn {r : AlignedRead α} (h : r ∈ irredundantReads R) :
    ¬ r.IsRedundantIn R :=
  (Finset.mem_filter.mp h).2

private theorem exists_irredundant_cover {r : AlignedRead α} (hr : r ∈ R) :
    ∃ r' ∈ irredundantReads R, r'.start ≤ r.start ∧ r.stop ≤ r'.stop ∧ r.AgreesWith r' := by
  classical
  let S := R.filter fun r' => r'.start ≤ r.start ∧ r.stop ≤ r'.stop ∧ r.AgreesWith r'
  have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hr, le_rfl, le_rfl, agreesWith_refl r⟩
  obtain ⟨r', hr'S, hmax⟩ := Finset.exists_max_image S (fun x => x.seq.length) ⟨r, hrS⟩
  obtain ⟨hr'R, h1, h2, hag⟩ := Finset.mem_filter.mp hr'S
  refine ⟨r', Finset.mem_filter.mpr ⟨hr'R, ?_⟩, h1, h2, hag⟩
  rintro ⟨r'', hr''R, hne, h1', h2', hag'⟩
  have hr''S : r'' ∈ S := Finset.mem_filter.mpr ⟨hr''R, h1'.trans h1, h2.trans h2',
    agreesWith_trans_of_covers h1 h2 hag hag'⟩
  have hle := hmax r'' hr''S
  simp only [stop] at h2'
  have hs : r'.start = r''.start := by omega
  have hl : r'.seq.length = r''.seq.length := by omega
  exact hne (eq_of_agreesWith hs hl hag').symm

private theorem stop_lt_of_precedes {a b : IrredundantRead R} (h : a.1.Precedes b.1) :
    a.1.stop < b.1.stop := by
  by_contra hc
  apply not_isRedundantIn b.2
  refine ⟨a.1, mem_of_mem_irredundantReads a.2, ?_, h.1.le, by omega, agreesWith_symm h.2.2⟩
  intro he
  rw [he] at h
  exact lt_irrefl _ h.1

private theorem start_lt_of_transGen {a b : IrredundantRead R}
    (h : Relation.TransGen (precedenceGraph R).Adj a b) : a.1.start < b.1.start := by
  induction h with
  | single h => exact h.1
  | tail _ h ih => exact ih.trans h.1

private theorem precedenceGraph_isAcyclic : (precedenceGraph R).IsAcyclic :=
  fun _ hv => lt_irrefl _ (start_lt_of_transGen hv)

private theorem eq_of_start_eq {a b : IrredundantRead R} (hs : a.1.start = b.1.start)
    (hag : a.1.AgreesWith b.1) : a = b := by
  by_contra hne
  have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
  rcases le_total a.1.stop b.1.stop with h | h
  · exact not_isRedundantIn a.2 ⟨b.1, mem_of_mem_irredundantReads b.2, hne'.symm, hs.ge, h, hag⟩
  · exact not_isRedundantIn b.2
      ⟨a.1, mem_of_mem_irredundantReads a.2, hne', hs.le, h, agreesWith_symm hag⟩

end Irredundant

/-! ### The read graph -/

section ReadGraph

variable [DecidableEq α] {R : Finset (AlignedRead α)} {n : ℕ}

/-- **Arcs from the source.** For a finite set `R` of aligned reads, a haplotype length `n` and an
irredundant read `r`, the read graph has the arc `source → read r` exactly when `r` starts at
position `0`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph) (edges from the source to all reads beginning at position 1). -/
@[simp]
theorem readGraph_adj_source_read (r : IrredundantRead R) :
    (readGraph R n).Adj .source (.read r) ↔ r.1.start = 0 :=
  Iff.rfl

/-- **Arcs into the sink.** For a finite set `R` of aligned reads, a haplotype length `n` and an
irredundant read `r`, the read graph has the arc `read r → sink` exactly when `r.1.stop = n`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph) (edges from all reads ending at position `n` to the sink). -/
@[simp]
theorem readGraph_adj_read_sink (r : IrredundantRead R) :
    (readGraph R n).Adj (.read r) .sink ↔ r.1.stop = n :=
  Iff.rfl

/-- **Arcs between reads.** For a finite set `R` of aligned reads, a haplotype length `n` and
irredundant reads `a`, `b`, the read graph has the arc `read a → read b` exactly when the
transitive reduction of `precedenceGraph R` has the arc `a → b`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph). -/
@[simp]
theorem readGraph_adj_read_read (a b : IrredundantRead R) :
    (readGraph R n).Adj (.read a) (.read b) ↔ (precedenceGraph R).transReduction.Adj a b :=
  Iff.rfl

private theorem not_adj_to_source (x : ReadVertex (IrredundantRead R)) :
    ¬ (readGraph R n).Adj x .source := by
  cases x <;> exact fun h => h

private theorem not_adj_from_sink (y : ReadVertex (IrredundantRead R)) :
    ¬ (readGraph R n).Adj .sink y := by
  cases y <;> exact fun h => h

private theorem not_adj_source_sink : ¬ (readGraph R n).Adj .source .sink := fun h => h

private theorem transGen_readGraph_of_transGen {a b : IrredundantRead R}
    (h : Relation.TransGen (precedenceGraph R).Adj a b) :
    Relation.TransGen (readGraph R n).Adj (.read a) (.read b) := by
  have h' := (transGen_transReduction_iff precedenceGraph_isAcyclic).mpr h
  exact Relation.TransGen.lift ReadVertex.read (fun x y hxy => hxy) a b h'

private theorem transGen_of_transGen_readGraph {x y : ReadVertex (IrredundantRead R)}
    (h : Relation.TransGen (readGraph R n).Adj x y) :
    ∀ a b, x = .read a → y = .read b → Relation.TransGen (precedenceGraph R).Adj a b := by
  induction h with
  | single hxy =>
    intro a b ha hb
    subst ha hb
    exact Relation.TransGen.single ((readGraph_adj_read_read a b).mp hxy).1
  | @tail z w hxz hzw ih =>
    intro a b ha hb
    subst hb
    cases z with
    | source =>
      exfalso
      cases hxz with
      | single h => exact not_adj_to_source _ h
      | tail _ h => exact not_adj_to_source _ h
    | sink => exact absurd hzw (not_adj_from_sink _)
    | read c =>
      exact (ih a c ha rfl).tail ((readGraph_adj_read_read c b).mp hzw).1

/-- **The read graph is acyclic.** For every finite set `R` of aligned reads and every haplotype
length `n`, the read graph `readGraph R n` has no directed cycle.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Definition (Read graph) (the read graph is an acyclic directed graph). -/
theorem readGraph_isAcyclic : (readGraph R n).IsAcyclic := by
  intro v hv
  cases v with
  | source =>
    cases hv with
    | single h => exact not_adj_to_source _ h
    | tail _ h => exact not_adj_to_source _ h
  | sink =>
    have key : ∀ {x y}, Relation.TransGen (readGraph R n).Adj x y → x ≠ .sink := by
      intro x y h
      induction h with
      | single h =>
        rintro rfl
        exact not_adj_from_sink _ h
      | tail _ _ ih => exact ih
    exact key hv rfl
  | read a =>
    exact precedenceGraph_isAcyclic a (transGen_of_transGen_readGraph hv a a rfl rfl)

private theorem exists_reads_of_chain_to_sink :
    ∀ (rest : List (ReadVertex (IrredundantRead R))) (a : IrredundantRead R),
      (ReadVertex.read a :: rest).IsChain (readGraph R n).Adj →
      (ReadVertex.read a :: rest).getLast? = some .sink →
      ∃ q : List (IrredundantRead R), (a :: q).IsChain (precedenceGraph R).Adj ∧
        ((a :: q).getLast (List.cons_ne_nil _ _)).1.stop = n ∧
        ∀ r, ReadVertex.read r ∈ (ReadVertex.read a :: rest) ↔ r ∈ a :: q
  | [], a, _, hl => by simp at hl
  | v :: rest, a, hch, hl => by
    rw [List.isChain_cons_cons] at hch
    obtain ⟨hav, hch'⟩ := hch
    rw [List.getLast?_cons_cons] at hl
    cases v with
    | source => exact absurd hav (not_adj_to_source _)
    | sink =>
      cases rest with
      | nil =>
        refine ⟨[], List.isChain_singleton a, hav, fun r => ?_⟩
        simp
      | cons w rest' =>
        rw [List.isChain_cons_cons] at hch'
        exact absurd hch'.1 (not_adj_from_sink _)
    | read b =>
      obtain ⟨q, hq, hql, hqm⟩ := exists_reads_of_chain_to_sink rest b hch' hl
      refine ⟨b :: q, ?_, ?_, fun r => ?_⟩
      · rw [List.isChain_cons_cons]
        exact ⟨((readGraph_adj_read_read a b).mp hav).1, hq⟩
      · rw [List.getLast_cons (List.cons_ne_nil _ _)]
        exact hql
      · rw [List.mem_cons, hqm r, ReadVertex.read.injEq]
        simp only [List.mem_cons]

private theorem exists_reads_of_isWalkBetween {p : List (ReadVertex (IrredundantRead R))}
    (hp : (readGraph R n).IsWalkBetween .source .sink p) :
    ∃ a q, (a :: q).IsChain (precedenceGraph R).Adj ∧ a.1.start = 0 ∧
      ((a :: q).getLast (List.cons_ne_nil _ _)).1.stop = n ∧
      ∀ r, ReadVertex.read r ∈ p ↔ r ∈ a :: q := by
  obtain ⟨hch, hh, hl⟩ := hp
  rcases p with _ | ⟨x, rest⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases rest with _ | ⟨v, rest⟩
    · simp at hl
    · rw [List.isChain_cons_cons] at hch
      rw [List.getLast?_cons_cons] at hl
      cases v with
      | source => exact absurd hch.1 (not_adj_to_source _)
      | sink => exact absurd hch.1 not_adj_source_sink
      | read a =>
        obtain ⟨q, hq, hql, hqm⟩ := exists_reads_of_chain_to_sink rest a hch.2 hl
        refine ⟨a, q, hq, hch.1, hql, fun r => ?_⟩
        rw [List.mem_cons, hqm r]
        simp

end ReadGraph

/-! ### Chains of reads -/

section Chains

variable [DecidableEq α] {R : Finset (AlignedRead α)} {n : ℕ}

private theorem pairwise_of_isChain_of_trans {β : Type*} {r : β → β → Prop}
    (htr : ∀ a b c, r a b → r b c → r a c) : ∀ {l : List β}, l.IsChain r → l.Pairwise r
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton r a
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := pairwise_of_isChain_of_trans htr h.2
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact htr _ _ _ h.1 ((List.pairwise_cons.mp ih).1 x hx)

private theorem reflTransGen_head_of_mem {β : Type*} {r : β → β → Prop} :
    ∀ {a : β} {l : List β}, (a :: l).IsChain r → ∀ y ∈ a :: l, Relation.ReflTransGen r a y
  | a, [], _, y, hy => by
    rw [List.mem_singleton] at hy
    rw [hy]
  | a, b :: l, h, y, hy => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head h.1 (reflTransGen_head_of_mem h.2 y hy)

private theorem pairwise_lt_of_isChain {q : List (IrredundantRead R)}
    (hq : q.IsChain (precedenceGraph R).Adj) :
    q.Pairwise fun a b => a.1.start < b.1.start ∧ a.1.stop < b.1.stop :=
  pairwise_of_isChain_of_trans (fun _ _ _ h₁ h₂ => ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩)
    (hq.imp fun _ _ h => ⟨h.1, stop_lt_of_precedes h⟩)

private theorem stop_lt_of_start_lt {q : List (IrredundantRead R)}
    (hq : q.Pairwise fun a b => a.1.start < b.1.start ∧ a.1.stop < b.1.stop)
    {x y : IrredundantRead R} (hx : x ∈ q) (hy : y ∈ q) (hxy : x.1.start < y.1.start) :
    x.1.stop < y.1.stop := by
  induction q with
  | nil => simp at hx
  | cons z q ih =>
    rw [List.pairwise_cons] at hq
    rcases List.mem_cons.mp hx with rfl | hx₁
    · rcases List.mem_cons.mp hy with rfl | hy₁
      · exact absurd hxy (lt_irrefl _)
      · exact (hq.1 y hy₁).2
    · rcases List.mem_cons.mp hy with rfl | hy₁
      · exact absurd (hq.1 x hx₁).1 (not_lt.mpr hxy.le)
      · exact ih hq.2 hx₁ hy₁

private theorem reflTransGen_of_start_le :
    ∀ {q : List (IrredundantRead R)}, q.IsChain (precedenceGraph R).Adj →
      ∀ x ∈ q, ∀ y ∈ q, x.1.start ≤ y.1.start →
        Relation.ReflTransGen (precedenceGraph R).Adj x y
  | [], _, x, hx, _, _, _ => by simp at hx
  | z :: q, hq, x, hx, y, hy, hxy => by
    have hpw := List.pairwise_cons.mp (pairwise_lt_of_isChain hq)
    rcases List.mem_cons.mp hx with rfl | hx₁
    · exact reflTransGen_head_of_mem hq y hy
    · rcases List.mem_cons.mp hy with rfl | hy₁
      · exact absurd (hpw.1 x hx₁).1 (not_lt.mpr hxy)
      · exact reflTransGen_of_start_le hq.tail x hx₁ y hy₁ hxy

private theorem exists_covers_of_isChain :
    ∀ (a : IrredundantRead R) (q : List (IrredundantRead R)),
      (a :: q).IsChain (precedenceGraph R).Adj →
      ∀ x, a.1.start ≤ x → x < ((a :: q).getLast (List.cons_ne_nil _ _)).1.stop →
        ∃ c ∈ a :: q, c.1.start ≤ x ∧ x < c.1.stop
  | a, [], _, x, h1, h2 => ⟨a, by simp, h1, by simpa using h2⟩
  | a, b :: q, hch, x, h1, h2 => by
    rw [List.isChain_cons_cons] at hch
    by_cases hx : x < a.1.stop
    · exact ⟨a, by simp, h1, hx⟩
    · have hov := hch.1.2.1
      have hab := hch.1.1
      obtain ⟨c, hc, hc1, hc2⟩ := exists_covers_of_isChain b q hch.2 x (by
        simp only [Overlaps] at hov
        omega) (by rwa [List.getLast_cons (List.cons_ne_nil _ _)] at h2)
      exact ⟨c, List.mem_cons_of_mem _ hc, hc1, hc2⟩

private theorem letterAt_eq_of_isChain :
    ∀ {q : List (IrredundantRead R)}, q.IsChain (precedenceGraph R).Adj →
      ∀ c ∈ q, ∀ d ∈ q, ∀ x, (c.1.letterAt x).isSome → (d.1.letterAt x).isSome →
        c.1.letterAt x = d.1.letterAt x
  | [], _, c, hc, _, _, _, _, _ => by simp at hc
  | a :: q, hq, c, hc, d, hd, x, hcx, hdx => by
    have ih := letterAt_eq_of_isChain hq.tail
    have key : ∀ d ∈ q, (a.1.letterAt x).isSome → (d.1.letterAt x).isSome →
        a.1.letterAt x = d.1.letterAt x := by
      intro d hd hax hdx
      rcases q with _ | ⟨b, q'⟩
      · simp at hd
      · have hpw := pairwise_lt_of_isChain hq.tail
        have hab : (precedenceGraph R).Adj a b := (List.isChain_cons_cons.mp hq).1
        have hbd : b.1.start ≤ d.1.start := by
          rcases List.mem_cons.mp hd with rfl | hd
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hpw).1 d hd).1.le
        have hstop := stop_lt_of_precedes hab
        have hbx : (b.1.letterAt x).isSome := by
          rw [isSome_letterAt_iff] at hax hdx ⊢
          omega
        exact (agreesWith_iff.mp hab.2.2 x hax hbx).trans
          (ih b (List.mem_cons_self) d hd x hbx hdx)
    rcases List.mem_cons.mp hc with rfl | hc₁
    · rcases List.mem_cons.mp hd with rfl | hd₁
      · rfl
      · exact key d hd₁ hcx hdx
    · rcases List.mem_cons.mp hd with rfl | hd₁
      · exact (key c hc₁ hdx hcx).symm
      · exact ih c hc₁ d hd₁ x hcx hdx

private theorem exists_precedes_into (hR : IsValidReadSet n R) {h : Fin n → α} :
    ∀ (a : IrredundantRead R) (q : List (IrredundantRead R)),
      (a :: q).IsChain (precedenceGraph R).Adj → (∀ c ∈ a :: q, ContainsRead h c.1) →
      ∀ r : IrredundantRead R, ContainsRead h r.1 → a.1.start < r.1.start →
        r.1.start < ((a :: q).getLast (List.cons_ne_nil _ _)).1.stop →
        ∃ c ∈ a :: q, (precedenceGraph R).Adj c r
  | a, [], _, hc, r, hr, h1, h2 => by
    have hrR := hR r.1 (mem_of_mem_irredundantReads r.2)
    have haR := hR a.1 (mem_of_mem_irredundantReads a.2)
    have hrs := start_lt_stop hrR.1
    refine ⟨a, by simp, h1, ?_, agreesWith_of_containsRead haR.2 (hc a (by simp)) hr⟩
    simp only [List.getLast_singleton] at h2
    simp only [Overlaps]
    omega
  | a, b :: q, hch, hc, r, hr, h1, h2 => by
    have hab : (precedenceGraph R).Adj a b := (List.isChain_cons_cons.mp hch).1
    by_cases hb : b.1.start < r.1.start
    · obtain ⟨c, hcm, hcr⟩ := exists_precedes_into hR b q hch.tail
        (fun c hc' => hc c (List.mem_cons_of_mem _ hc')) r hr hb
        (by rwa [List.getLast_cons (List.cons_ne_nil _ _)] at h2)
      exact ⟨c, List.mem_cons_of_mem _ hcm, hcr⟩
    · have hrR := hR r.1 (mem_of_mem_irredundantReads r.2)
      have haR := hR a.1 (mem_of_mem_irredundantReads a.2)
      have hrs := start_lt_stop hrR.1
      have hov := hab.2.1
      have hab1 := hab.1
      refine ⟨a, by simp, h1, ?_, agreesWith_of_containsRead haR.2 (hc a (by simp)) hr⟩
      simp only [Overlaps] at hov ⊢
      omega

private theorem exists_precedes_out_of (hR : IsValidReadSet n R) {h : Fin n → α} :
    ∀ (a : IrredundantRead R) (q : List (IrredundantRead R)),
      (a :: q).IsChain (precedenceGraph R).Adj → (∀ c ∈ a :: q, ContainsRead h c.1) →
      ∀ r : IrredundantRead R, ContainsRead h r.1 → a.1.start < r.1.stop →
        r.1.stop < ((a :: q).getLast (List.cons_ne_nil _ _)).1.stop →
        ∃ c ∈ a :: q, (precedenceGraph R).Adj r c := by
  intro a q
  induction q generalizing a with
  | nil =>
    intro _ hc r hr h1 h2
    simp only [List.getLast_singleton] at h2
    have hrR := hR r.1 (mem_of_mem_irredundantReads r.2)
    have hstart : r.1.start < a.1.start := by
      by_contra hc'
      apply not_isRedundantIn r.2
      refine ⟨a.1, mem_of_mem_irredundantReads a.2, fun he => ?_, by omega, h2.le,
        agreesWith_of_containsRead hrR.2 hr (hc a (by simp))⟩
      rw [he] at h2
      exact lt_irrefl _ h2
    refine ⟨a, by simp, hstart, ?_, agreesWith_of_containsRead hrR.2 hr (hc a (by simp))⟩
    simp only [Overlaps]
    omega
  | cons b q ih =>
    intro hch hc r hr h1 h2
    have hab : (precedenceGraph R).Adj a b := (List.isChain_cons_cons.mp hch).1
    have hrR := hR r.1 (mem_of_mem_irredundantReads r.2)
    by_cases hlt : r.1.stop < a.1.stop
    · have hstart : r.1.start < a.1.start := by
        by_contra hc'
        apply not_isRedundantIn r.2
        refine ⟨a.1, mem_of_mem_irredundantReads a.2, fun he => ?_, by omega, hlt.le,
          agreesWith_of_containsRead hrR.2 hr (hc a (by simp))⟩
        rw [he] at hlt
        exact lt_irrefl _ hlt
      refine ⟨a, by simp, hstart, ?_, agreesWith_of_containsRead hrR.2 hr (hc a (by simp))⟩
      simp only [Overlaps]
      omega
    · have hov := hab.2.1
      have hab1 := hab.1
      obtain ⟨c, hcm, hrc⟩ := ih b hch.tail (fun c hc' => hc c (List.mem_cons_of_mem _ hc'))
        r hr (by simp only [Overlaps] at hov; omega)
        (by rwa [List.getLast_cons (List.cons_ne_nil _ _)] at h2)
      exact ⟨c, List.mem_cons_of_mem _ hcm, hrc⟩

end Chains

/-! ### Haplotypes and paths -/

section Haplotypes

variable [DecidableEq α] {R : Finset (AlignedRead α)} {n : ℕ}

/-- **Each source-to-sink path spells one haplotype.** Let `R` be a finite set of aligned reads,
let `n` be a haplotype length, and let `p` be a path of `readGraph R n` from `source` to
`sink`. Then exactly one haplotype `h : Fin n → α` contains every read `r` whose
vertex `read r` lies on `p`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(a path in the read graph from the source to the sink corresponds to a haplotype that is
completely consistent with `R`). -/
theorem existsUnique_containsRead_of_isPathBetween
    {p : List (ReadVertex (IrredundantRead R))}
    (hp : (readGraph R n).IsPathBetween .source .sink p) :
    ∃! h : Fin n → α, ∀ r, ReadVertex.read r ∈ p → ContainsRead h r.1 := by
  classical
  obtain ⟨a, q, hq, ha, hl, hmem⟩ := exists_reads_of_isWalkBetween hp.1
  have hcov : ∀ x : Fin n, ∃ c ∈ a :: q, (c.1.letterAt x).isSome := fun x => by
    obtain ⟨c, hc, h1, h2⟩ := exists_covers_of_isChain a q hq x (by omega) (by omega)
    exact ⟨c, hc, (isSome_letterAt_iff _ _).mpr ⟨h1, h2⟩⟩
  choose f hf hfs using hcov
  refine ⟨fun x => ((f x).1.letterAt x).get (hfs x), fun r hr x hx => ?_, fun h' hh' => ?_⟩
  · rw [letterAt_eq_of_isChain hq r ((hmem r).mp hr) (f x) (hf x) x hx (hfs x)]
    exact (Option.some_get _).symm
  · funext x
    have e := hh' (f x) ((hmem _).mpr (hf x)) x (hfs x)
    apply Option.some.inj
    rw [← e]
    exact (Option.some_get _).symm

private theorem reads_of_isCompletelyConsistent {h : Fin n → α}
    (hcons : IsCompletelyConsistent R n h) :
    ∃ p a q, (readGraph R n).IsPathBetween .source .sink p ∧
      (a :: q).IsChain (precedenceGraph R).Adj ∧ a.1.start = 0 ∧
      ((a :: q).getLast (List.cons_ne_nil _ _)).1.stop = n ∧
      (∀ r, ReadVertex.read r ∈ p ↔ r ∈ a :: q) ∧ ∀ c ∈ a :: q, ContainsRead h c.1 := by
  obtain ⟨p, hp, hc⟩ := hcons
  obtain ⟨a, q, hq, ha, hl, hmem⟩ := exists_reads_of_isWalkBetween hp.1
  exact ⟨p, a, q, hp, hq, ha, hl, hmem, fun c hcq => hc c ((hmem c).mpr hcq)⟩

private theorem reach_source (hR : IsValidReadSet n R) {h : Fin n → α}
    (hcons : IsCompletelyConsistent R n h) {r : IrredundantRead R} (hr : ContainsRead h r.1) :
    Relation.ReflTransGen (readGraph R n).Adj .source (.read r) := by
  by_cases h0 : r.1.start = 0
  · exact Relation.ReflTransGen.single h0
  obtain ⟨p, a, q, hp, hq, ha, hl, hmem, hc⟩ := reads_of_isCompletelyConsistent hcons
  have hrR := hR r.1 (mem_of_mem_irredundantReads r.2)
  have hrs := start_lt_stop hrR.1
  obtain ⟨c, hcm, hcr⟩ := exists_precedes_into hR a q hq hc r hr (by omega)
    (by rw [hl]; omega)
  have hsc := ((exists_isPathBetween_mem_iff readGraph_isAcyclic).mp
    ⟨p, hp, (hmem c).mpr hcm⟩).1
  exact hsc.trans (transGen_readGraph_of_transGen (Relation.TransGen.single hcr)).to_reflTransGen

private theorem reach_sink (hR : IsValidReadSet n R) {h : Fin n → α}
    (hcons : IsCompletelyConsistent R n h) {r : IrredundantRead R} (hr : ContainsRead h r.1) :
    Relation.ReflTransGen (readGraph R n).Adj (.read r) .sink := by
  have hrR := hR r.1 (mem_of_mem_irredundantReads r.2)
  by_cases hn : r.1.stop = n
  · exact Relation.ReflTransGen.single hn
  obtain ⟨p, a, q, hp, hq, ha, hl, hmem, hc⟩ := reads_of_isCompletelyConsistent hcons
  have hrs := start_lt_stop hrR.1
  obtain ⟨c, hcm, hrc⟩ := exists_precedes_out_of hR a q hq hc r hr (by omega)
    (by rw [hl]; omega)
  have hct := ((exists_isPathBetween_mem_iff readGraph_isAcyclic).mp
    ⟨p, hp, (hmem c).mpr hcm⟩).2
  exact (transGen_readGraph_of_transGen (Relation.TransGen.single hrc)).to_reflTransGen.trans hct

/-- Irredundant reads contained in one completely consistent haplotype are joined by walks of
the precedence digraph in one direction. -/
private theorem reflTransGen_or_of_containsRead (hR : IsValidReadSet n R) {h : Fin n → α}
    (hcons : IsCompletelyConsistent R n h) {a b : IrredundantRead R}
    (ha : ContainsRead h a.1) (hb : ContainsRead h b.1) :
    Relation.ReflTransGen (precedenceGraph R).Adj a b ∨
      Relation.ReflTransGen (precedenceGraph R).Adj b a := by
  obtain ⟨p, a₀, q, hp, hq, ha₀, hl, hmem, hc⟩ := reads_of_isCompletelyConsistent hcons
  have key : ∀ x y : IrredundantRead R, ContainsRead h x.1 → ContainsRead h y.1 →
      x.1.start < y.1.start → Relation.ReflTransGen (precedenceGraph R).Adj x y := by
    intro x y hx hy hxy
    have hxR := hR x.1 (mem_of_mem_irredundantReads x.2)
    have hyR := hR y.1 (mem_of_mem_irredundantReads y.2)
    have hxs := start_lt_stop hxR.1
    have hys := start_lt_stop hyR.1
    by_cases hov : x.1.Overlaps y.1
    · exact Relation.ReflTransGen.single ⟨hxy, hov, agreesWith_of_containsRead hxR.2 hx hy⟩
    have hgap : x.1.stop ≤ y.1.start := by
      simp only [Overlaps] at hov
      omega
    obtain ⟨c, hcm, hxc⟩ := exists_precedes_out_of hR a₀ q hq hc x hx (by omega)
      (by rw [hl]; omega)
    obtain ⟨d, hdm, hdy⟩ := exists_precedes_into hR a₀ q hq hc y hy (by omega)
      (by rw [hl]; omega)
    by_cases hcd : c.1.start ≤ d.1.start
    · exact (Relation.ReflTransGen.single hxc).trans
        ((reflTransGen_of_start_le hq c hcm d hdm hcd).trans (Relation.ReflTransGen.single hdy))
    · have hdc := stop_lt_of_start_lt (pairwise_lt_of_isChain hq) hdm hcm (by omega)
      have hov1 := hxc.2.1
      have hov2 := hdy.2.1
      have h1 := hxc.1
      have h2 := hdy.1
      have hcR := hR c.1 (mem_of_mem_irredundantReads c.2)
      refine (Relation.ReflTransGen.single hxc).trans (Relation.ReflTransGen.single
        ⟨?_, ?_, agreesWith_of_containsRead hcR.2 (hc c hcm) hy⟩)
      · simp only [Overlaps] at hov1
        omega
      · simp only [Overlaps] at hov1 hov2 ⊢
        omega
  rcases lt_trichotomy a.1.start b.1.start with h₁ | h₁ | h₁
  · exact Or.inl (key a b ha hb h₁)
  · have haR := hR a.1 (mem_of_mem_irredundantReads a.2)
    obtain rfl := eq_of_start_eq h₁ (agreesWith_of_containsRead haR.2 ha hb)
    exact Or.inl Relation.ReflTransGen.refl
  · exact Or.inr (key b a hb ha h₁)

private theorem reflTransGen_readGraph_of_reflTransGen {a b : IrredundantRead R}
    (h : Relation.ReflTransGen (precedenceGraph R).Adj a b) :
    Relation.ReflTransGen (readGraph R n).Adj (.read a) (.read b) := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
  · rw [h]
  · exact (transGen_readGraph_of_transGen h).to_reflTransGen

/-- **Explaining reads by consistent haplotypes (read form).** Let `R` be a finite set of
aligned reads that is valid for the haplotype length `n`. The completely consistent haplotypes
form an explaining set for `R` if and only if, for every irredundant read `r`, the vertex
`read r` lies on some path of `readGraph R n` from `source` to `sink`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Proposition. -/
theorem isExplainingSet_iff_forall_read (hR : IsValidReadSet n R) :
    IsExplainingSet {h | IsCompletelyConsistent R n h} R ↔
      ∀ r : IrredundantRead R,
        ∃ p, (readGraph R n).IsPathBetween .source .sink p ∧ ReadVertex.read r ∈ p := by
  constructor
  · intro hex r
    obtain ⟨h, hcons, hr⟩ := hex r.1 (mem_of_mem_irredundantReads r.2)
    exact (exists_isPathBetween_mem_iff readGraph_isAcyclic).mpr
      ⟨reach_source hR hcons hr, reach_sink hR hcons hr⟩
  · intro hpath r hrR
    obtain ⟨r', hr', h1, h2, hag⟩ := exists_irredundant_cover hrR
    obtain ⟨p, hp, hmem⟩ := hpath ⟨r', hr'⟩
    obtain ⟨h, hh, -⟩ := existsUnique_containsRead_of_isPathBetween hp
    exact ⟨h, ⟨p, hp, hh⟩, containsRead_of_cover h1 h2 hag (hh _ hmem)⟩

/-- **Explaining reads by consistent haplotypes.** Let `R` be a nonempty finite set of aligned
reads that is valid for the haplotype length `n`. The completely consistent haplotypes form an
explaining set for `R` if and only if every vertex of `readGraph R n` lies on some path from
`source` to `sink`.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction",
Proposition. -/
theorem isExplainingSet_iff_forall_vertex (hR : IsValidReadSet n R) (hne : R.Nonempty) :
    IsExplainingSet {h | IsCompletelyConsistent R n h} R ↔
      ∀ v, ∃ p, (readGraph R n).IsPathBetween .source .sink p ∧ v ∈ p := by
  rw [isExplainingSet_iff_forall_read hR]
  constructor
  · intro hpath v
    obtain ⟨r, hr⟩ := hne
    obtain ⟨r', hr', -⟩ := exists_irredundant_cover hr
    obtain ⟨p, hp, hmem⟩ := hpath ⟨r', hr'⟩
    cases v with
    | source => exact ⟨p, hp, List.mem_of_mem_head? hp.1.2.1⟩
    | sink => exact ⟨p, hp, List.mem_of_getLast? hp.1.2.2⟩
    | read r => exact hpath r
  · exact fun h r => h (.read r)

end Haplotypes

/-! ### Minimal explaining sets and covers -/

section Covers

variable [DecidableEq α] {R : Finset (AlignedRead α)} {n : ℕ}

private theorem reach_of_forall (h : ∀ v, ∃ p, (readGraph R n).IsPathBetween .source .sink p ∧
    v ∈ p) (v : ReadVertex (IrredundantRead R)) :
    Relation.ReflTransGen (readGraph R n).Adj .source v ∧
      Relation.ReflTransGen (readGraph R n).Adj v .sink :=
  (exists_isPathBetween_mem_iff readGraph_isAcyclic).mp (h v)

/-- A cover of the read graph by paths from the source to the sink yields an explaining set of
consistent haplotypes with no more haplotypes. -/
private theorem exists_explaining_of_cover {P : Finset (List _)}
    (hP : (readGraph R n).IsSTPathCover .source .sink P) :
    ∃ H : Finset (Fin n → α), (∀ h ∈ H, IsCompletelyConsistent R n h) ∧
      IsExplainingSet (H : Set (Fin n → α)) R ∧ H.card ≤ P.card := by
  classical
  have hspell : ∀ p ∈ P, ∃ h : Fin n → α, ∀ r, ReadVertex.read r ∈ p → ContainsRead h r.1 :=
    fun p hp => (existsUnique_containsRead_of_isPathBetween (hP.1 p hp)).exists
  let f : {p // p ∈ P} → (Fin n → α) := fun p => Classical.choose (hspell p.1 p.2)
  have hf : ∀ p : {p // p ∈ P}, ∀ r, ReadVertex.read r ∈ p.1 → ContainsRead (f p) r.1 :=
    fun p => Classical.choose_spec (hspell p.1 p.2)
  refine ⟨P.attach.image f, ?_, ?_, Finset.card_image_le.trans (Finset.card_attach).le⟩
  · intro h hh
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hh
    exact ⟨p.1, hP.1 p.1 p.2, hf p⟩
  · intro r hrR
    obtain ⟨r', hr', h1, h2, hag⟩ := exists_irredundant_cover hrR
    obtain ⟨p, hp, hmem⟩ := hP.2 (.read ⟨r', hr'⟩)
    exact ⟨f ⟨p, hp⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
      containsRead_of_cover h1 h2 hag (hf ⟨p, hp⟩ _ hmem)⟩

private theorem minExplainingSetSize_le {P : Finset (List _)}
    (hP : (readGraph R n).IsSTPathCover .source .sink P) :
    minExplainingSetSize R n ≤ P.card := by
  obtain ⟨H, hH, hex, hcard⟩ := exists_explaining_of_cover hP
  rw [minExplainingSetSize]
  refine (Nat.sInf_le ?_).trans hcard
  exact ⟨H, hH, hex, rfl⟩

/-- An explaining set of consistent haplotypes yields a cover of the read graph by paths from
the source to the sink with no more paths. -/
private theorem minSTPathCoverSize_le (hR : IsValidReadSet n R)
    (hall : ∀ v, ∃ p, (readGraph R n).IsPathBetween .source .sink p ∧ v ∈ p)
    {H : Finset (Fin n → α)} (hH : ∀ h ∈ H, IsCompletelyConsistent R n h)
    (hex : IsExplainingSet (H : Set (Fin n → α)) R) :
    (readGraph R n).minSTPathCoverSize .source .sink ≤ H.card := by
  classical
  have hpath : ∀ h ∈ H, ∃ p, (readGraph R n).IsPathBetween .source .sink p ∧
      ∀ x ∈ (Finset.univ.filter fun r : IrredundantRead R => ContainsRead h r.1).image
        ReadVertex.read, x ∈ p := by
    intro h hh
    refine exists_isPathBetween_forall_mem readGraph_isAcyclic
      ((reach_of_forall hall .source).2) (fun x _ => (reach_of_forall hall x).1)
      (fun x _ => (reach_of_forall hall x).2) ?_
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rcases reflTransGen_or_of_containsRead hR (hH h hh) (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2 with h' | h'
    · exact Or.inl (reflTransGen_readGraph_of_reflTransGen h')
    · exact Or.inr (reflTransGen_readGraph_of_reflTransGen h')
  let g : {h // h ∈ H} → List (ReadVertex (IrredundantRead R)) :=
    fun h => Classical.choose (hpath h.1 h.2)
  have hg := fun h : {h // h ∈ H} => Classical.choose_spec (hpath h.1 h.2)
  have hne : H.Nonempty := by
    obtain ⟨p, hp, -⟩ := hall .source
    obtain ⟨a, -, -, -, -, -⟩ := exists_reads_of_isWalkBetween hp.1
    obtain ⟨h, hh, -⟩ := hex a.1 (mem_of_mem_irredundantReads a.2)
    exact ⟨h, hh⟩
  have hcov : (readGraph R n).IsSTPathCover .source .sink (H.attach.image g) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hp
      exact (hg h).1
    · intro v
      obtain ⟨h₀, hh₀⟩ := hne
      cases v with
      | source =>
        exact ⟨g ⟨h₀, hh₀⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
          List.mem_of_mem_head? (hg ⟨h₀, hh₀⟩).1.1.2.1⟩
      | sink =>
        exact ⟨g ⟨h₀, hh₀⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
          List.mem_of_getLast? (hg ⟨h₀, hh₀⟩).1.1.2.2⟩
      | read r =>
        obtain ⟨h, hh, hr⟩ := hex r.1 (mem_of_mem_irredundantReads r.2)
        exact ⟨g ⟨h, hh⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
          (hg ⟨h, hh⟩).2 _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))⟩
  rw [minSTPathCoverSize]
  refine (Nat.sInf_le ?_).trans ((Finset.card_image_le (s := H.attach) (f := g)).trans
    (Finset.card_attach).le)
  exact ⟨_, hcov, rfl⟩

/-- **Minimal explaining sets are minimal covers.** Let `R` be a finite set of aligned reads that
is valid for the haplotype length `n`, and suppose that every vertex of `readGraph R n` lies on
a path from `source` to `sink`. Then a smallest explaining set of completely consistent
haplotypes has as many haplotypes as a smallest set of paths from `source` to `sink` covering
all vertices.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(an explaining set of completely consistent haplotypes is precisely a cover of the read
graph). -/
theorem minExplainingSetSize_eq_minSTPathCoverSize (hR : IsValidReadSet n R)
    (hall : ∀ v, ∃ p, (readGraph R n).IsPathBetween .source .sink p ∧ v ∈ p) :
    minExplainingSetSize R n = (readGraph R n).minSTPathCoverSize .source .sink := by
  have hcov : ∃ P, (readGraph R n).IsSTPathCover .source .sink P :=
    (exists_isSTPathCover_iff readGraph_isAcyclic).mpr (reach_of_forall hall)
  obtain ⟨P, hP, hPcard⟩ := Nat.sInf_mem (s := {k | ∃ P : Finset
    (List (ReadVertex (IrredundantRead R))),
    (readGraph R n).IsSTPathCover .source .sink P ∧ P.card = k})
    (by obtain ⟨P, hP⟩ := hcov; exact ⟨_, P, hP, rfl⟩)
  obtain ⟨H₀, hH₀, hex₀, -⟩ := exists_explaining_of_cover hP
  obtain ⟨H, hH, hex, hHcard⟩ := Nat.sInf_mem (s := {k | ∃ H : Finset (Fin n → α),
    (∀ h ∈ H, IsCompletelyConsistent R n h) ∧ IsExplainingSet (H : Set (Fin n → α)) R ∧
      H.card = k}) ⟨_, H₀, hH₀, hex₀, rfl⟩
  apply le_antisymm
  · rw [minSTPathCoverSize, ← hPcard]
    exact minExplainingSetSize_le hP
  · rw [minExplainingSetSize, ← hHcard]
    exact minSTPathCoverSize_le hR hall hH hex

/-- **Minimal explaining sets and the width of the read graph.** Let `R` be a finite set of
aligned reads that is valid for the haplotype length `n`, and suppose that every vertex of
`readGraph R n` lies on a path from `source` to `sink`. Then a smallest explaining set of
completely consistent haplotypes has as many haplotypes as the maximum antichain size of the
reachability order of the read graph (`toPartialOrder (transClosure (readGraph R n))`).

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(statement headed "Dilworth's Theorem"). -/
theorem minExplainingSetSize_eq_maxAntichainSize (hR : IsValidReadSet n R)
    (hall : ∀ v, ∃ p, (readGraph R n).IsPathBetween .source .sink p ∧ v ∈ p) :
    minExplainingSetSize R n =
      maxAntichainSize (transClosure (readGraph R n))
        (isTransitiveDAG_transClosure _ readGraph_isAcyclic) := by
  rw [minExplainingSetSize_eq_minSTPathCoverSize hR hall]
  exact minSTPathCoverSize_eq_maxAntichainSize readGraph_isAcyclic (reach_of_forall hall)

private theorem irredundant_nonempty
    (hall : ∀ v, ∃ p, (readGraph R n).IsPathBetween .source .sink p ∧ v ∈ p) :
    Nonempty (IrredundantRead R) := by
  obtain ⟨p, hp, -⟩ := hall .source
  obtain ⟨a, -⟩ := exists_reads_of_isWalkBetween hp.1
  exact ⟨a⟩

/-- Finitely many chains of irredundant reads covering all irredundant reads yield a cover of
the read graph by paths from the source to the sink with no more paths. -/
private theorem minSTPathCoverSize_le_of_chains
    (hall : ∀ v, ∃ p, (readGraph R n).IsPathBetween .source .sink p ∧ v ∈ p)
    {C : Finset (Finset (IrredundantRead R))}
    (hC : ∀ c ∈ C, ∀ a ∈ c, ∀ b ∈ c,
      Relation.ReflTransGen (readGraph R n).Adj (.read a) (.read b) ∨
        Relation.ReflTransGen (readGraph R n).Adj (.read b) (.read a))
    (hcov : ∀ r, ∃ c ∈ C, r ∈ c) :
    (readGraph R n).minSTPathCoverSize .source .sink ≤ C.card := by
  classical
  have hpath : ∀ c ∈ C, ∃ p, (readGraph R n).IsPathBetween .source .sink p ∧
      ∀ x ∈ c.image ReadVertex.read, x ∈ p := by
    intro c hc
    refine exists_isPathBetween_forall_mem readGraph_isAcyclic
      ((reach_of_forall hall .source).2) (fun x _ => (reach_of_forall hall x).1)
      (fun x _ => (reach_of_forall hall x).2) ?_
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hC c hc a ha b hb
  let g : {c // c ∈ C} → List (ReadVertex (IrredundantRead R)) :=
    fun c => Classical.choose (hpath c.1 c.2)
  have hg := fun c : {c // c ∈ C} => Classical.choose_spec (hpath c.1 c.2)
  obtain ⟨r₀⟩ := irredundant_nonempty hall
  obtain ⟨c₀, hc₀, -⟩ := hcov r₀
  have hcover : (readGraph R n).IsSTPathCover .source .sink (C.attach.image g) := by
    refine ⟨fun p hp => ?_, fun v => ?_⟩
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hp
      exact (hg c).1
    · cases v with
      | source =>
        exact ⟨g ⟨c₀, hc₀⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
          List.mem_of_mem_head? (hg ⟨c₀, hc₀⟩).1.1.2.1⟩
      | sink =>
        exact ⟨g ⟨c₀, hc₀⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
          List.mem_of_getLast? (hg ⟨c₀, hc₀⟩).1.1.2.2⟩
      | read r =>
        obtain ⟨c, hc, hrc⟩ := hcov r
        exact ⟨g ⟨c, hc⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
          (hg ⟨c, hc⟩).2 _ (Finset.mem_image_of_mem _ hrc)⟩
  rw [minSTPathCoverSize]
  refine (Nat.sInf_le ?_).trans ((Finset.card_image_le (s := C.attach) (f := g)).trans
    (Finset.card_attach).le)
  exact ⟨_, hcover, rfl⟩

/-- **Minimum chain covers of the read poset.** Let `R` be a finite set of aligned reads that is
valid for the haplotype length `n`, and suppose that every vertex of `readGraph R n` lies on a
path from `source` to `sink`. Call a finite set `C` of finite sets of irredundant reads a chain
cover when any two distinct reads in one member of `C` are joined by a path of the read graph in
one direction and every irredundant read lies in some member of `C`. Then the least number of
members of a chain cover is the size of a smallest explaining set of completely consistent
haplotypes.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(statement headed "Dilworth's Theorem" and Algorithm 2), and Methods, section "Proof of
Dilworth's Theorem". -/
theorem isLeast_card_readChainCover (hR : IsValidReadSet n R)
    (hall : ∀ v, ∃ p, (readGraph R n).IsPathBetween .source .sink p ∧ v ∈ p) :
    IsLeast {k | ∃ C : Finset (Finset (IrredundantRead R)),
        (∀ c ∈ C, ∀ a ∈ c, ∀ b ∈ c, a ≠ b →
          Relation.TransGen (readGraph R n).Adj (.read a) (.read b) ∨
            Relation.TransGen (readGraph R n).Adj (.read b) (.read a)) ∧
        (∀ r, ∃ c ∈ C, r ∈ c) ∧ C.card = k}
      (minExplainingSetSize R n) := by
  classical
  have hlow : ∀ C : Finset (Finset (IrredundantRead R)),
      (∀ c ∈ C, ∀ a ∈ c, ∀ b ∈ c, a ≠ b →
        Relation.TransGen (readGraph R n).Adj (.read a) (.read b) ∨
          Relation.TransGen (readGraph R n).Adj (.read b) (.read a)) →
      (∀ r, ∃ c ∈ C, r ∈ c) → minExplainingSetSize R n ≤ C.card := by
    intro C hC hcov
    rw [minExplainingSetSize_eq_minSTPathCoverSize hR hall]
    refine minSTPathCoverSize_le_of_chains hall (fun c hc a ha b hb => ?_) hcov
    by_cases hab : a = b
    · subst hab
      exact Or.inl Relation.ReflTransGen.refl
    · rcases hC c hc a ha b hb hab with h | h
      · exact Or.inl h.to_reflTransGen
      · exact Or.inr h.to_reflTransGen
  refine ⟨?_, fun k ⟨C, hC, hcov, hk⟩ => hk ▸ hlow C hC hcov⟩
  have hcov₀ : ∃ P, (readGraph R n).IsSTPathCover .source .sink P :=
    (exists_isSTPathCover_iff readGraph_isAcyclic).mpr (reach_of_forall hall)
  obtain ⟨P₀, hP₀⟩ := hcov₀
  obtain ⟨H₀, hH₀, hex₀, -⟩ := exists_explaining_of_cover hP₀
  obtain ⟨H, hH, hex, hHcard⟩ := Nat.sInf_mem (s := {k | ∃ H : Finset (Fin n → α),
    (∀ h ∈ H, IsCompletelyConsistent R n h) ∧ IsExplainingSet (H : Set (Fin n → α)) R ∧
      H.card = k}) ⟨_, H₀, hH₀, hex₀, rfl⟩
  let chain : (Fin n → α) → Finset (IrredundantRead R) :=
    fun h => Finset.univ.filter fun r => ContainsRead h r.1
  have hC : ∀ c ∈ H.image chain, ∀ a ∈ c, ∀ b ∈ c, a ≠ b →
      Relation.TransGen (readGraph R n).Adj (.read a) (.read b) ∨
        Relation.TransGen (readGraph R n).Adj (.read b) (.read a) := by
    intro c hc a ha b hb hab
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hc
    rcases reflTransGen_or_of_containsRead hR (hH h hh) (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2 with h' | h'
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h' with e | e
      · exact absurd e.symm hab
      · exact Or.inl (transGen_readGraph_of_transGen e)
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h' with e | e
      · exact absurd e hab
      · exact Or.inr (transGen_readGraph_of_transGen e)
  have hcovC : ∀ r, ∃ c ∈ H.image chain, r ∈ c := by
    intro r
    obtain ⟨h, hh, hr⟩ := hex r.1 (mem_of_mem_irredundantReads r.2)
    exact ⟨chain h, Finset.mem_image_of_mem _ hh,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  refine ⟨H.image chain, hC, hcovC, le_antisymm ?_ (hlow _ hC hcovC)⟩
  rw [minExplainingSetSize, ← hHcard]
  exact Finset.card_image_le

private theorem isGreatest_of_order {V : Type*} [Fintype V] (T : Digraph V)
    (hT : IsTransitiveDAG T) :
    IsGreatest {k | ∃ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ T.Adj a b) ∧ A.card = k}
      (maxAntichainSize T hT) := by
  let _ : PartialOrder V := toPartialOrder T hT
  constructor
  · obtain ⟨A, hA, hcard⟩ :=
      MathlibExt.Combinatorics.Order.DilworthWanted.exists_isAntichain_card_eq_maxAntichainSize
        (α := V)
    refine ⟨A, fun a ha b hb hab h => hA ha hb hab (Or.inr h), hcard⟩
  · rintro k ⟨A, hA, rfl⟩
    have hanti : IsAntichain (· ≤ ·) (A : Set V) := by
      intro a ha b hb hab h
      rcases h with h | h
      · exact hab h
      · exact hA a ha b hb hab h
    exact MathlibExt.Combinatorics.Order.DilworthWanted.card_le_maxAntichainSize hanti

private theorem readReachability_isTransitiveDAG :
    IsTransitiveDAG (readReachability R n) where
  irrefl _ h := readGraph_isAcyclic _ h
  trans _ _ _ h₁ h₂ := Relation.TransGen.trans h₁ h₂

open MathlibExt.Combinatorics.Order.DilworthWanted
  (exists_isChainCoverFin_card_eq_minChainCoverSize) in
/-- **Largest antichains of irredundant reads.** Let `R` be a finite set of aligned reads that is
valid for the haplotype length `n`, and suppose that every vertex of `readGraph R n` lies on a
path from `source` to `sink`. Then the largest number of irredundant reads no two of which are
joined by a path of the read graph is the size of a smallest explaining set of completely
consistent haplotypes.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction"
(statement headed "Dilworth's Theorem": the size of the largest set of vertices with no paths
between its elements). -/
theorem isGreatest_card_readAntichain (hR : IsValidReadSet n R)
    (hall : ∀ v, ∃ p, (readGraph R n).IsPathBetween .source .sink p ∧ v ∈ p) :
    IsGreatest {k | ∃ A : Finset (IrredundantRead R), (∀ a ∈ A, ∀ b ∈ A, a ≠ b →
        ¬ Relation.TransGen (readGraph R n).Adj (.read a) (.read b)) ∧ A.card = k}
      (minExplainingSetSize R n) := by
  have hT := readReachability_isTransitiveDAG (R := R) (n := n)
  have hmin := isLeast_card_readChainCover hR hall
  have hG := isGreatest_of_order (readReachability R n) hT
  -- the order width equals the least chain cover by Dilworth
  have hdil : maxAntichainSize (readReachability R n) hT = minExplainingSetSize R n := by
    classical
    let _ : PartialOrder (IrredundantRead R) := toPartialOrder _ hT
    have hD := MathlibExt.Combinatorics.Order.DilworthWanted.dilworth_decomposition
      (α := IrredundantRead R)
    change MathlibExt.Combinatorics.Order.DilworthWanted.maxAntichainSize _ = _
    rw [hD]
    apply le_antisymm
    · obtain ⟨C, hC, hcov, hk⟩ := hmin.1
      rw [← hk]
      refine MathlibExt.Combinatorics.Order.DilworthWanted.minChainCoverSize_le_card
        ⟨fun c hc a ha b hb hab => ?_, hcov⟩
      rcases hC c hc a ha b hb hab with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · obtain ⟨C, hC, hk⟩ := exists_isChainCoverFin_card_eq_minChainCoverSize
        (α := IrredundantRead R)
      rw [← hk]
      refine hmin.2 ⟨C, fun c hc a ha b hb hab => ?_, hC.2, rfl⟩
      rcases hC.1 c hc ha hb hab with h | h
      · rcases h with h | h
        · exact absurd h hab
        · exact Or.inl h
      · rcases h with h | h
        · exact absurd h.symm hab
        · exact Or.inr h
  rw [← hdil]
  exact hG

/-- **Minimal covers by maximum matching.** Let `R` be a finite set of aligned reads that is valid
for the haplotype length `n`, and suppose that every vertex of `readGraph R n` lies on a path from
`source` to `sink`. Then the size of a smallest explaining set of completely consistent
haplotypes plus the matching number of the bipartite double cover
`doubleCover (readReachability R n)` (two copies of the irredundant reads, `r` in the first joined
to `s` in the second when the read graph has a path from `r` to `s`) equals the number of
irredundant reads.

Source: N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi,
R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS
Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (a
minimal cover can be computed by solving a maximum matching problem), and Methods, section
"Proof of Dilworth's Theorem". -/
theorem minExplainingSetSize_add_matchingNum (hR : IsValidReadSet n R)
    (hall : ∀ v, ∃ p, (readGraph R n).IsPathBetween .source .sink p ∧ v ∈ p) :
    minExplainingSetSize R n + matchingNum (doubleCover (readReachability R n)) =
      (irredundantReads R).card := by
  have hT := readReachability_isTransitiveDAG (R := R) (n := n)
  have h := minPathCoverSize_add_matchingNum (readReachability R n) hT
  rw [minPathCover_eq_maxAntichain _ hT, Fintype.card_coe] at h
  have hG := isGreatest_of_order (readReachability R n) hT
  have hA := isGreatest_card_readAntichain hR hall
  rw [hA.unique hG]
  exact h

end Covers

end Domains.Biology.ComputationalBiology.HaplotypeReadGraph
