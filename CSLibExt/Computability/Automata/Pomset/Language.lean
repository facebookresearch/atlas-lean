/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Pomset.Order

/-!
# Series-parallel rational expressions

Sequential and parallel iteration each include the empty pomset. One does not turn parallel
composition into an interleaving of words. Kappé et al., Definitions 2.6–2.8,
<https://arxiv.org/abs/1812.03058v2>.
-/

@[expose] public section

namespace Cslib.Pomset

/-- The `n`-fold product of `L` under the binary product `op`, by recursion on `n`:
$0 \mapsto \{1\}$, where $1$ is the empty pomset `empty`, and
$n + 1 \mapsto \{\mathrm{op}\ u\ v \mid u \in L,\ v \in \mathrm{iterate}\ n\}$. The two Kleene
closures use this recursion with different binary products. -/
def iterate {α : Type*} (op : Pom α → Pom α → Pom α) (L : Set (Pom α)) : ℕ → Set (Pom α)
  | 0 => {empty}
  | n + 1 => Set.image2 op L (iterate op L n)

/-- Series-parallel rational expressions, including sequential and parallel iteration. -/
inductive Expr (α : Type*) where
  | zero | one | letter (a : α)
  | union (e f : Expr α) | seq (e f : Expr α) | par (e f : Expr α)
  | star (e : Expr α) | parallelStar (e : Expr α)

/-- The set $[\![e]\!]$ of pomsets denoted by an expression $e$, by structural recursion: `zero`
denotes $\emptyset$, `one` the set $\{1\}$ of the empty pomset, `letter` $a$ the set holding the
one-event pomset $a$, `union` $e\ f$ the union $[\![e]\!] \cup [\![f]\!]$, `seq` $e\ f$ and `par`
$e\ f$ the sets $\{u \cdot v \mid u \in [\![e]\!],\ v \in [\![f]\!]\}$ and
$\{u \parallel v \mid u \in [\![e]\!],\ v \in [\![f]\!]\}$ of sequential and parallel products, and
`star` $e$ and `parallelStar` $e$ the unions
$\bigcup_{n \in \mathbb{N}} \mathrm{iterate}\ \mathrm{seq}\ [\![e]\!]\ n$ and
$\bigcup_{n \in \mathbb{N}} \mathrm{iterate}\ \mathrm{par}\ [\![e]\!]\ n$. The two iterations are
unions over all finite repetition counts, including zero. -/
def Expr.denote {α : Type*} : Expr α → Set (Pom α)
  | .zero => ∅
  | .one => {empty}
  | .letter a => {atom a}
  | .union e f => e.denote ∪ f.denote
  | .seq e f => Set.image2 Cslib.Pomset.seq e.denote f.denote
  | .par e f => Set.image2 Cslib.Pomset.par e.denote f.denote
  | .star e => ⋃ n : ℕ, iterate Cslib.Pomset.seq e.denote n
  | .parallelStar e => ⋃ n : ℕ, iterate Cslib.Pomset.par e.denote n

/-- A pomset language is series-parallel rational if it is denoted by an spr-expression. -/
def SPRational {α : Type*} (L : Set (Pom α)) : Prop := ∃ e : Expr α, e.denote = L

private theorem iterate_sp {α : Type*} {op : Pom α → Pom α → Pom α} {L : Set (Pom α)}
    (hop : ∀ {p q}, SeriesParallel p → SeriesParallel q → SeriesParallel (op p q))
    (hL : ∀ p ∈ L, SeriesParallel p) (n : ℕ) : ∀ p ∈ iterate op L n, SeriesParallel p := by
  induction n with
  | zero => rintro p (rfl : p = empty); exact .empty
  | succ n ih =>
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact hop (hL p hp) (ih q hq)

/-- Expression semantics is supported on the series-parallel pomsets. -/
theorem Expr.seriesParallel_of_mem {α : Type*} (e : Expr α) :
    ∀ p ∈ e.denote, SeriesParallel p := by
  induction e with
  | zero => exact fun _ h => h.elim
  | one => rintro _ rfl; exact .empty
  | letter a => rintro _ rfl; exact .atom a
  | union e f ih jh =>
    rintro p (h | h)
    · exact ih p h
    · exact jh p h
  | seq e f ih jh => rintro _ ⟨p, hp, q, hq, rfl⟩; exact .seq (ih _ hp) (jh _ hq)
  | par e f ih jh => rintro _ ⟨p, hp, q, hq, rfl⟩; exact .par (ih _ hp) (jh _ hq)
  | star e ih =>
    intro p h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    exact iterate_sp SeriesParallel.seq ih n p hn
  | parallelStar e ih =>
    intro p h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    exact iterate_sp SeriesParallel.par ih n p hn

end Cslib.Pomset
