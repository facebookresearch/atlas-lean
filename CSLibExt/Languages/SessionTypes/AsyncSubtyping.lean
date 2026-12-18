/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.SessionTypes.Multiparty.RecursiveTypes

/-!
# Asynchronous subtyping of binary session types

Binary session types built from output selection, input branching and recursion, their
unfolding, input contexts, and the asynchronous subtyping relation, following Definitions 2.1–2.4
of Bravetti, Carbone and Zavattaro. Section 2.2 of their paper presents this relation as
corresponding to the subtyping relation of Mostrous and Yoshida applied to these session types
(not read; unverified), and takes input contexts from Chen, Dezani-Ciancaglini and Yoshida and
from Mostrous and Yoshida (not read; unverified); the expanded version of the paper of Chen,
Dezani-Ciancaglini and Yoshida defines input contexts as asynchronous contexts, with a payload
type on each input branch (Definition 4.5 of Chen, Dezani-Ciancaglini, Scalas and Yoshida). A
binary session type $T$ is an asynchronous subtype of $S$ when some subtyping relation contains
the pair $(T, S)$; asynchronous subtyping is then itself the largest subtyping relation.

## Main definitions

* `BinarySessionType L`: binary session types over a type `L` of labels.
* `BinarySessionType.unfoldOne`, `BinarySessionType.unfoldN`: one-step and iterated unfolding.
* `InputContext L`, `InputContext.holes`, `InputContext.WellFormed`, `InputContext.fill`:
  input contexts, their hole numbers, well-formedness and filling.
* `AsyncSubtypingClauses R T S`: the pair `(T, S)` satisfies the four clauses of asynchronous
  subtyping with respect to the relation `R`.
* `IsAsyncSubtypingRelation R`: every pair of `R` satisfies the clauses with respect to `R`.
* `AsyncSubtype T S`: `T` is an asynchronous subtype of `S`.

## Main results

* `isGreatest_asyncSubtype`: asynchronous subtyping is a subtyping relation and contains every
  subtyping relation.
* `asyncSubtype_iff`: asynchronous subtyping is a fixed point of its clauses.
* `AsyncSubtype.coind`: coinduction up to asynchronous subtyping.
* `AsyncSubtype.of_unfoldN_eq`, `AsyncSubtype.refl`: every unfolding of a binary session type,
  and in particular the type itself, is an asynchronous subtype of it.

## Implementation notes

`BinarySessionType L` is `RecType Empty Bool L`: there are no action heads, the choice head
`true` marks an output selection and `false` an input branching, recursion variables are de
Bruijn indices, and `RecType.substAt` is the capture-avoiding substitution used by unfolding.
The labelled continuations of a choice form an ordered list. `BinarySessionType.unfoldOne` is
the source's one-step unfolding, which also unfolds under selections and branchings, whereas
`RecType.unfold` unfolds only a top-level $\mu$.

Terms are raw syntax: the labels of a choice may repeat, which the source excludes, and terms
may have free variables and unguarded recursion, which the source's grammar allows. Where a
clause of a subtyping relation uses the continuation of a label, `AsyncSubtypingClauses` asks
for some continuation carrying that label; when the labels of each choice are pairwise distinct,
that continuation is unique, and it is the one the source uses. With this reading every binary
session type, repeated labels included, is an asynchronous subtype of itself
(`AsyncSubtype.refl`).

Input contexts number their holes by natural numbers; a well-formed context numbers its holes
$1, \dots, m$, each exactly once, so a hole numbered $0$ makes a context ill-formed.

## References

* [M. Bravetti, M. Carbone and G. Zavattaro, *Undecidability of Asynchronous Session
  Subtyping*][bravetti2017undecidability]
* [T. Chen, M. Dezani-Ciancaglini, A. Scalas and N. Yoshida, *On the Preciseness of Subtyping in
  Session Types* (Definition 4.5)][chen2017preciseness]
* [D. Mostrous and N. Yoshida, *Session typing and asynchronous subtyping for the higher-order
  π-calculus*, Information and Computation 241 (2015), 227–263
  (not read; unverified)][mostrous2015session]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SessionTypes

/-- **Binary session types.** A binary session type over a type $L$ of labels is a term of the
grammar

$$T ::= \oplus\{l_i : T_i\}_{i \in I} \mid \&\{l_i : T_i\}_{i \in I} \mid \mu \mathbf{t}.T \mid
\mathbf{t} \mid \mathbf{end},$$

with labels $l_i \in L$, output selection $\oplus$, input branching $\&$, recursion
$\mu \mathbf{t}.T$ binding the recursion variable $\mathbf{t}$ in $T$, recursion variables
$\mathbf{t}$, and termination $\mathbf{end}$. The labelled continuations $(l_i, T_i)_{i \in I}$ of
a selection or branching form a finite ordered list, possibly empty, whose labels need not be
pairwise distinct. Recursion variables are de Bruijn indices ($\mu$ binds the index $0$ of its
body), and a term may have free variables and unguarded recursion such as
$\mu \mathbf{t}.\mathbf{t}$.

Source: introduced here, for the session types of [M. Bravetti, M. Carbone and G. Zavattaro,
*Undecidability of Asynchronous Session Subtyping* (Definition 2.1)][bravetti2017undecidability],
which requires the labels of each selection and branching to be pairwise distinct. -/
abbrev BinarySessionType (L : Type) : Type :=
  RecType Empty Bool L

/-- **Choices of binary session types.** The labelled continuations $(l_i, T_i)_{i \in I}$ of an
output selection $\oplus\{l_i : T_i\}_{i \in I}$ or an input branching
$\&\{l_i : T_i\}_{i \in I}$ of binary session types over a type $L$ of labels: a finite ordered
list of pairs of a label $l_i \in L$ and a binary session type $T_i$, possibly empty, whose labels
need not be pairwise distinct.

Source: introduced here, for the selections and branchings of [M. Bravetti, M. Carbone and
G. Zavattaro, *Undecidability of Asynchronous Session Subtyping*
(Definition 2.1)][bravetti2017undecidability], whose labels are pairwise distinct. -/
abbrev BinarySessionType.Branches (L : Type) : Type :=
  RecType.Branches Empty Bool L

namespace BinarySessionType

variable {L : Type}

mutual
/-- **One-step unfolding of binary session types.** The one-step unfolding $\mathrm{unfold}^1$ of
binary session types over a type $L$ of labels maps $\mu \mathbf{t}.T$ to
$T\{\mu \mathbf{t}.T / \mathbf{t}\}$, the body $T$ with $\mu \mathbf{t}.T$ substituted for the
bound variable $\mathbf{t}$ (capture-avoiding substitution, with no further unfolding inside the
result). It maps $\oplus\{l_i : T_i\}_{i \in I}$ to
$\oplus\{l_i : \mathrm{unfold}^1(T_i)\}_{i \in I}$ and $\&\{l_i : T_i\}_{i \in I}$ to
$\&\{l_i : \mathrm{unfold}^1(T_i)\}_{i \in I}$, keeping the labels and their order, and it leaves
recursion variables and $\mathbf{end}$ unchanged.

Source: introduced here, for the one-step unfolding $\mathrm{unfold}^1$ of [M. Bravetti,
M. Carbone and G. Zavattaro, *Undecidability of Asynchronous Session Subtyping*
(Definition 2.2)][bravetti2017undecidability], which is defined there for session types, whose
selections and branchings have pairwise distinct labels. -/
def unfoldOne : BinarySessionType L → BinarySessionType L
  | .end => .end
  | .act head _ => head.elim
  | .choice head branches => .choice head (Branches.unfoldOne branches)
  | .mu body => body.substAt 0 (.mu body)
  | .var index => .var index

/-- **One-step unfolding of a choice.** For a finite ordered list $(l_i, T_i)_{i \in I}$ of
labelled continuations of binary session types over a type $L$ of labels, the list
$(l_i, \mathrm{unfold}^1(T_i))_{i \in I}$, where the one-step unfolding $\mathrm{unfold}^1$ maps
$\mu \mathbf{t}.T$ to $T\{\mu \mathbf{t}.T / \mathbf{t}\}$, acts componentwise on the
continuations of selections and branchings, and leaves recursion variables and $\mathbf{end}$
unchanged.

Source: introduced here, for the one-step unfolding $\mathrm{unfold}^1$ of the continuations of
selections and branchings in [M. Bravetti, M. Carbone and G. Zavattaro, *Undecidability of
Asynchronous Session Subtyping* (Definition 2.2)][bravetti2017undecidability], which is defined
there for session types, whose selections and branchings have pairwise distinct labels. -/
def Branches.unfoldOne : Branches L → Branches L
  | .nil => .nil
  | .cons label head tail => .cons label (unfoldOne head) (Branches.unfoldOne tail)
end

/-- **Iterated unfolding of binary session types.** For a binary session type $T$ over a type $L$
of labels and $n \in \mathbb{N}$, the $n$-unfolding $\mathrm{unfold}^n(T)$ is given by
$\mathrm{unfold}^0(T) = T$ and
$\mathrm{unfold}^{n+1}(T) = \mathrm{unfold}^1(\mathrm{unfold}^n(T))$, where the one-step
unfolding $\mathrm{unfold}^1$ maps $\mu \mathbf{t}.T'$ to $T'\{\mu \mathbf{t}.T' / \mathbf{t}\}$,
acts componentwise on the continuations of selections and branchings, and leaves recursion
variables and $\mathbf{end}$ unchanged.

Source: introduced here, for the $n$-unfolding of [M. Bravetti, M. Carbone and G. Zavattaro,
*Undecidability of Asynchronous Session Subtyping* (Definition 2.2)][bravetti2017undecidability],
which is defined there for session types, whose selections and branchings have pairwise distinct
labels. -/
def unfoldN : ℕ → BinarySessionType L → BinarySessionType L
  | 0, T => T
  | n + 1, T => unfoldOne (unfoldN n T)

@[simp]
theorem unfoldN_zero (T : BinarySessionType L) : unfoldN 0 T = T :=
  rfl

@[simp]
theorem unfoldN_succ (n : ℕ) (T : BinarySessionType L) :
    unfoldN (n + 1) T = unfoldOne (unfoldN n T) :=
  rfl

end BinarySessionType

mutual
/-- **Input contexts.** An input context over a type $L$ of labels is a term of the grammar
$\mathcal{A} ::= [\,]^n \mid \&\{l_i : \mathcal{A}_i\}_{i \in I}$: either a hole $[\,]^n$
numbered by a natural number $n$, or an input branching whose labelled continuations
$(l_i, \mathcal{A}_i)_{i \in I}$, with labels $l_i \in L$, are input contexts and form a finite
ordered list, possibly empty, whose labels need not be pairwise distinct.

Source: introduced here, for the input contexts of [M. Bravetti, M. Carbone and G. Zavattaro,
*Undecidability of Asynchronous Session Subtyping* (Definition 2.3)][bravetti2017undecidability],
which are session types with holes there, so that their labels are pairwise distinct, and whose
holes are numbered there by positive integers. Section 2.2 there takes input contexts from Chen,
Dezani-Ciancaglini and Yoshida, whose expanded version [T. Chen, M. Dezani-Ciancaglini,
A. Scalas and N. Yoshida, *On the Preciseness of Subtyping in Session Types*
(Definition 4.5)][chen2017preciseness] defines them as asynchronous contexts, with a payload type
on each input branch, and from [D. Mostrous and N. Yoshida, *Session typing and asynchronous
subtyping for the higher-order π-calculus*, Information and Computation 241 (2015), 227–263
(not read; unverified)][mostrous2015session]. -/
inductive InputContext (L : Type) where
  | hole (index : ℕ) : InputContext L
  | branch (branches : InputContext.Branches L) : InputContext L

/-- **Branches of an input context.** The labelled continuations $(l_i, \mathcal{A}_i)_{i \in I}$
of an input branching $\&\{l_i : \mathcal{A}_i\}_{i \in I}$ in an input context over a type $L$ of
labels, where an input context is a hole $[\,]^n$ numbered by a natural number $n$ or an input
branching of input contexts: a finite ordered list of pairs of a label $l_i \in L$ and an input
context $\mathcal{A}_i$, possibly empty, whose labels need not be pairwise distinct.

Source: introduced here, for the input branchings of the input contexts of [M. Bravetti,
M. Carbone and G. Zavattaro, *Undecidability of Asynchronous Session Subtyping*
(Definition 2.3)][bravetti2017undecidability], which are session types with holes there, so that
their labels are pairwise distinct. -/
inductive InputContext.Branches (L : Type) where
  | nil : InputContext.Branches L
  | cons (label : L) (head : InputContext L) (tail : InputContext.Branches L) :
    InputContext.Branches L
end

namespace InputContext

variable {L : Type}

mutual
/-- **Hole numbers of an input context.** For an input context $\mathcal{A}$ over a type $L$ of
labels (a hole $[\,]^n$ numbered by a natural number $n$, or an input branching of input
contexts), the list of the numbers $n$ of the holes $[\,]^n$ of $\mathcal{A}$, from left to right,
with repetitions.

Source: introduced here, for the holes of the input contexts of [M. Bravetti, M. Carbone and
G. Zavattaro, *Undecidability of Asynchronous Session Subtyping*
(Definition 2.3)][bravetti2017undecidability], which are numbered there by positive integers. -/
def holes : InputContext L → List ℕ
  | .hole index => [index]
  | .branch branches => Branches.holes branches

/-- **Hole numbers of the branches of an input context.** For a finite ordered list
$(l_i, \mathcal{A}_i)_{i \in I}$ of labelled input contexts over a type $L$ of labels, the list of
the numbers $n$ of the holes $[\,]^n$ of the $\mathcal{A}_i$, from left to right, with
repetitions.

Source: introduced here, for the holes of the input contexts of [M. Bravetti, M. Carbone and
G. Zavattaro, *Undecidability of Asynchronous Session Subtyping*
(Definition 2.3)][bravetti2017undecidability], which are numbered there by positive integers. -/
def Branches.holes : Branches L → List ℕ
  | .nil => []
  | .cons _ head tail => holes head ++ Branches.holes tail
end

/-- **Well-formed input contexts.** An input context $\mathcal{A}$ over a type $L$ of labels (a
hole $[\,]^n$ numbered by a natural number $n$, or an input branching of input contexts) is well
formed when, for some $m \ge 1$, the numbers of its holes, read from left to right, are a
permutation of $1, \dots, m$: $\mathcal{A}$ has exactly one hole $[\,]^k$ for each $k$ with
$1 \le k \le m$, and no other hole.

Source: introduced here, for the well-formed input contexts of [M. Bravetti, M. Carbone and
G. Zavattaro, *Undecidability of Asynchronous Session Subtyping*
(Definition 2.3)][bravetti2017undecidability], whose holes are numbered there by positive
integers. -/
def WellFormed (A : InputContext L) : Prop :=
  ∃ m, 1 ≤ m ∧ A.holes.Perm (List.range' 1 m)

mutual
/-- **Filling an input context.** For an input context $\mathcal{A}$ over a type $L$ of labels (a
hole $[\,]^n$ numbered by a natural number $n$, or an input branching of input contexts) and
binary session types $T_k$ over $L$ for $k \in \mathbb{N}$, the binary session type
$\mathcal{A}[T_k]^k$ obtained from $\mathcal{A}$ by replacing each hole $[\,]^k$ by $T_k$; each
input branching of $\mathcal{A}$ becomes an input branching $\&$ with the same labels in the same
order.

Source: introduced here, for the filling of input contexts of [M. Bravetti, M. Carbone and
G. Zavattaro, *Undecidability of Asynchronous Session Subtyping*
(Definition 2.3)][bravetti2017undecidability], which is defined there only for well-formed input
contexts, whose holes $1, \dots, m$ it fills with types $T_1, \dots, T_m$. -/
def fill (f : ℕ → BinarySessionType L) : InputContext L → BinarySessionType L
  | .hole index => f index
  | .branch branches => .choice false (Branches.fill f branches)

/-- **Filling the branches of an input context.** For a finite ordered list
$(l_i, \mathcal{A}_i)_{i \in I}$ of labelled input contexts over a type $L$ of labels and binary
session types $T_k$ over $L$ for $k \in \mathbb{N}$, the list
$(l_i, \mathcal{A}_i[T_k]^k)_{i \in I}$ of labelled binary session types, where
$\mathcal{A}_i[T_k]^k$ replaces each hole $[\,]^k$ of $\mathcal{A}_i$ by $T_k$.

Source: introduced here, for the filling of input contexts of [M. Bravetti, M. Carbone and
G. Zavattaro, *Undecidability of Asynchronous Session Subtyping*
(Definition 2.3)][bravetti2017undecidability], which is defined there only for well-formed input
contexts, whose holes $1, \dots, m$ it fills with types $T_1, \dots, T_m$. -/
def Branches.fill (f : ℕ → BinarySessionType L) : Branches L → BinarySessionType.Branches L
  | .nil => .nil
  | .cons label head tail => .cons label (fill f head) (Branches.fill f tail)
end

end InputContext

open BinarySessionType

variable {L : Type}

/-- **Clauses of asynchronous subtyping.** For a relation $\mathcal{R}$ on binary session types
over a type $L$ of labels, a pair $(T, S)$ of binary session types over $L$ satisfies the clauses
of asynchronous subtyping with respect to $\mathcal{R}$ when the four conditions below hold. In
them, $\mathrm{unfold}^n$ is the $n$-unfolding, which unfolds each $\mu \mathbf{t}.T'$ to
$T'\{\mu \mathbf{t}.T' / \mathbf{t}\}$, componentwise under selections and branchings, $n$ times;
an input context $\mathcal{A}$ is a hole $[\,]^k$ numbered by a natural number $k$ or an input
branching of input contexts, it is well formed when the numbers of its holes are $1, \dots, m$
for some $m \ge 1$, each occurring exactly once, and $\mathcal{A}[S'_k]^k$ is $\mathcal{A}$ with
each hole $[\,]^k$ replaced by $S'_k$.

1. If $T = \mathbf{end}$, then $\mathrm{unfold}^n(S) = \mathbf{end}$ for some $n \ge 0$.
2. If $T = \oplus\{l_i : T_i\}_{i \in I}$, then there are $n \ge 0$, a well-formed input context
   $\mathcal{A}$ and lists $(l_j, S_{kj})_{j \in J_k}$ of labelled continuations, one for each
   $k \in \mathbb{N}$, such that
   $\mathrm{unfold}^n(S) = \mathcal{A}[\oplus\{l_j : S_{kj}\}_{j \in J_k}]^k$; for every hole
   number $k$ of $\mathcal{A}$, every label $l_i$ of $T$ is a label of the list
   $(l_j, S_{kj})_{j \in J_k}$; and for every $i \in I$ there are binary session types $S'_k$,
   $k \in \mathbb{N}$, with $(l_i, S'_k)$ in the list $(l_j, S_{kj})_{j \in J_k}$ for every hole
   number $k$ of $\mathcal{A}$, such that $(T_i, \mathcal{A}[S'_k]^k) \in \mathcal{R}$.
3. If $T = \&\{l_i : T_i\}_{i \in I}$, then $\mathrm{unfold}^n(S) = \&\{l_j : S_j\}_{j \in J}$
   for some $n \ge 0$ and some list $(l_j, S_j)_{j \in J}$ of labelled continuations whose labels
   are all labels of $T$, such that for every $j \in J$ some $i \in I$ with $l_i = l_j$ has
   $(T_i, S_j) \in \mathcal{R}$.
4. If $T = \mu \mathbf{t}.T'$, then $(T'\{T / \mathbf{t}\}, S) \in \mathcal{R}$, where $T$ is
   substituted for the bound variable $\mathbf{t}$.

No condition applies when $T$ is a recursion variable.

Source: introduced here, for the four clauses of the subtyping relations of [M. Bravetti,
M. Carbone and G. Zavattaro, *Undecidability of Asynchronous Session Subtyping*
(Definition 2.4)][bravetti2017undecidability], which are stated there for session types whose
selections and branchings have pairwise distinct labels. -/
def AsyncSubtypingClauses (R : BinarySessionType L → BinarySessionType L → Prop)
    (T S : BinarySessionType L) : Prop :=
  (T = .end → ∃ n, unfoldN n S = .end) ∧
  (∀ branches, T = .choice true branches →
    ∃ (n : ℕ) (A : InputContext L) (selections : ℕ → BinarySessionType.Branches L),
      A.WellFormed ∧ unfoldN n S = A.fill (fun k => .choice true (selections k)) ∧
      (∀ k ∈ A.holes, ∀ label ∈ branches.labels, label ∈ (selections k).labels) ∧
      ∀ label T', (label, T') ∈ branches.entries →
        ∃ S' : ℕ → BinarySessionType L,
          (∀ k ∈ A.holes, (label, S' k) ∈ (selections k).entries) ∧ R T' (A.fill S')) ∧
  (∀ branches, T = .choice false branches →
    ∃ (n : ℕ) (branches' : BinarySessionType.Branches L),
      unfoldN n S = .choice false branches' ∧
      (∀ label ∈ branches'.labels, label ∈ branches.labels) ∧
      ∀ label S', (label, S') ∈ branches'.entries →
        ∃ T', (label, T') ∈ branches.entries ∧ R T' S') ∧
  (∀ body, T = .mu body → R (body.substAt 0 T) S)

/-- **Subtyping relations on binary session types.** A relation $\mathcal{R}$ on binary session
types over a type $L$ of labels is a subtyping relation when every pair $(T, S) \in \mathcal{R}$
satisfies the four clauses of asynchronous subtyping with respect to $\mathcal{R}$. With
$\mathrm{unfold}^n$ the $n$-unfolding (each $\mu \mathbf{t}.T_0$ unfolded to
$T_0\{\mu \mathbf{t}.T_0 / \mathbf{t}\}$, componentwise under selections and branchings, $n$
times), input contexts $\mathcal{A}$ (holes $[\,]^k$ numbered by natural numbers $k$, and input
branchings of input contexts) and $\mathcal{A}[S'_k]^k$ the filling of the holes $[\,]^k$ of
$\mathcal{A}$ by the types $S'_k$, these are:
(1) if $T = \mathbf{end}$, then $\mathrm{unfold}^n(S) = \mathbf{end}$ for some $n$;
(2) if $T = \oplus\{l_i : T_i\}_{i \in I}$, then
$\mathrm{unfold}^n(S) = \mathcal{A}[\oplus\{l_j : S_{kj}\}_{j \in J_k}]^k$ for some $n$, some
well-formed input context $\mathcal{A}$ (its holes numbered $1, \dots, m$, $m \ge 1$, each once)
and some lists $(l_j, S_{kj})_{j \in J_k}$, $k \in \mathbb{N}$, such that every $l_i$ is a label
of the $k$-th list for every hole number $k$ of $\mathcal{A}$, and for every $i \in I$ some types
$S'_k$ with $(l_i, S'_k)$ in the $k$-th list for every hole number $k$ of $\mathcal{A}$ satisfy
$(T_i, \mathcal{A}[S'_k]^k) \in \mathcal{R}$;
(3) if $T = \&\{l_i : T_i\}_{i \in I}$, then $\mathrm{unfold}^n(S) = \&\{l_j : S_j\}_{j \in J}$ for
some $n$ and some list whose labels are all labels of $T$, such that for every $j \in J$ some
$i \in I$ with $l_i = l_j$ has $(T_i, S_j) \in \mathcal{R}$;
(4) if $T = \mu \mathbf{t}.T'$, then $(T'\{T / \mathbf{t}\}, S) \in \mathcal{R}$.
No condition applies when $T$ is a recursion variable.

Source: introduced here, for the subtyping relations of [M. Bravetti, M. Carbone and
G. Zavattaro, *Undecidability of Asynchronous Session Subtyping*
(Definition 2.4)][bravetti2017undecidability], which are defined there for session types whose
selections and branchings have pairwise distinct labels. -/
def IsAsyncSubtypingRelation (R : BinarySessionType L → BinarySessionType L → Prop) : Prop :=
  ∀ T S, R T S → AsyncSubtypingClauses R T S

/-- **Asynchronous subtyping of binary session types.** A binary session type $T$ over a type $L$
of labels is an asynchronous subtype of a binary session type $S$ over $L$, written $T \le S$,
when $(T, S) \in \mathcal{R}$ for some subtyping relation $\mathcal{R}$, that is, some relation on
binary session types over $L$ such that every pair $(T', S') \in \mathcal{R}$ satisfies the
following, with $\mathrm{unfold}^n$ the $n$-unfolding (each $\mu \mathbf{t}.T_0$ unfolded to
$T_0\{\mu \mathbf{t}.T_0 / \mathbf{t}\}$, componentwise under selections and branchings, $n$
times), input contexts $\mathcal{A}$ (holes $[\,]^k$ numbered by natural numbers $k$, and input
branchings of input contexts) and $\mathcal{A}[S''_k]^k$ the filling of the holes $[\,]^k$ of
$\mathcal{A}$ by the types $S''_k$:
(1) if $T' = \mathbf{end}$, then $\mathrm{unfold}^n(S') = \mathbf{end}$ for some $n$;
(2) if $T' = \oplus\{l_i : T'_i\}_{i \in I}$, then
$\mathrm{unfold}^n(S') = \mathcal{A}[\oplus\{l_j : S_{kj}\}_{j \in J_k}]^k$ for some $n$, some
well-formed input context $\mathcal{A}$ (its holes numbered $1, \dots, m$, $m \ge 1$, each once)
and some lists $(l_j, S_{kj})_{j \in J_k}$, $k \in \mathbb{N}$, such that every $l_i$ is a label
of the $k$-th list for every hole number $k$ of $\mathcal{A}$, and for every $i \in I$ some types
$S''_k$ with $(l_i, S''_k)$ in the $k$-th list for every hole number $k$ of $\mathcal{A}$ satisfy
$(T'_i, \mathcal{A}[S''_k]^k) \in \mathcal{R}$;
(3) if $T' = \&\{l_i : T'_i\}_{i \in I}$, then $\mathrm{unfold}^n(S') = \&\{l_j : S_j\}_{j \in J}$
for some $n$ and some list whose labels are all labels of $T'$, such that for every $j \in J$
some $i \in I$ with $l_i = l_j$ has $(T'_i, S_j) \in \mathcal{R}$;
(4) if $T' = \mu \mathbf{t}.T''$, then $(T''\{T' / \mathbf{t}\}, S') \in \mathcal{R}$.
No condition applies when $T'$ is a recursion variable.

Source: introduced here, for the asynchronous subtyping of [M. Bravetti, M. Carbone and
G. Zavattaro, *Undecidability of Asynchronous Session Subtyping*
(Definition 2.4)][bravetti2017undecidability], which is defined there for session types whose
selections and branchings have pairwise distinct labels, and which Section 2.2 there presents as
corresponding to the subtyping relation of [D. Mostrous and N. Yoshida, *Session typing and
asynchronous subtyping for the higher-order π-calculus*, Information and Computation 241 (2015),
227–263 (not read; unverified)][mostrous2015session] applied to those session types. -/
def AsyncSubtype (T S : BinarySessionType L) : Prop :=
  ∃ R, IsAsyncSubtypingRelation R ∧ R T S

theorem AsyncSubtypingClauses.mono {R R' : BinarySessionType L → BinarySessionType L → Prop}
    (h : ∀ T S, R T S → R' T S) {T S : BinarySessionType L}
    (hTS : AsyncSubtypingClauses R T S) : AsyncSubtypingClauses R' T S := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hTS
  refine ⟨h₁, fun branches hT => ?_, fun branches hT => ?_, fun body hT => h _ _ (h₄ body hT)⟩
  · obtain ⟨n, A, selections, hA, hS, hlabels, hrel⟩ := h₂ branches hT
    refine ⟨n, A, selections, hA, hS, hlabels, fun label T' hmem => ?_⟩
    obtain ⟨S', hS', hR⟩ := hrel label T' hmem
    exact ⟨S', hS', h _ _ hR⟩
  · obtain ⟨n, branches', hS, hlabels, hrel⟩ := h₃ branches hT
    refine ⟨n, branches', hS, hlabels, fun label S' hmem => ?_⟩
    obtain ⟨T', hT', hR⟩ := hrel label S' hmem
    exact ⟨T', hT', h _ _ hR⟩

theorem isAsyncSubtypingRelation_asyncSubtype :
    IsAsyncSubtypingRelation (AsyncSubtype (L := L)) := by
  rintro T S ⟨R, hR, hTS⟩
  exact (hR T S hTS).mono fun _ _ h => ⟨R, hR, h⟩

/-- **Asynchronous subtyping is the largest subtyping relation.** On binary session types over a
type $L$ of labels, asynchronous subtyping $\le$ is itself a subtyping relation, that is, each of
its pairs satisfies the four clauses of asynchronous subtyping with respect to $\le$, and it
contains every subtyping relation $\mathcal{R}$: $(T, S) \in \mathcal{R}$ implies $T \le S$.
Here a subtyping relation is a relation each of whose pairs satisfies the four clauses with
respect to it, and $T \le S$ means that some subtyping relation contains $(T, S)$.

Source: derived here, for the subtyping relations of [M. Bravetti, M. Carbone and G. Zavattaro,
*Undecidability of Asynchronous Session Subtyping* (Definition 2.4)][bravetti2017undecidability].
-/
theorem isGreatest_asyncSubtype :
    IsGreatest {R | IsAsyncSubtypingRelation R} (AsyncSubtype (L := L)) :=
  ⟨isAsyncSubtypingRelation_asyncSubtype, fun _ hR _ _ h => ⟨_, hR, h⟩⟩

/-- **Asynchronous subtyping is a fixed point of its clauses.** For binary session types $T$ and
$S$ over a type $L$ of labels, $T \le S$ holds exactly when the pair $(T, S)$ satisfies the four
clauses of asynchronous subtyping with respect to $\le$ itself. Here $T \le S$ means that some
subtyping relation, a relation each of whose pairs satisfies the four clauses with respect to
it, contains $(T, S)$.

Source: derived here, for the subtyping relations of [M. Bravetti, M. Carbone and G. Zavattaro,
*Undecidability of Asynchronous Session Subtyping* (Definition 2.4)][bravetti2017undecidability].
-/
theorem asyncSubtype_iff {T S : BinarySessionType L} :
    AsyncSubtype T S ↔ AsyncSubtypingClauses AsyncSubtype T S := by
  refine ⟨fun h => isAsyncSubtypingRelation_asyncSubtype T S h, fun h => ?_⟩
  refine ⟨fun U V => AsyncSubtypingClauses AsyncSubtype U V ∨ AsyncSubtype U V, ?_, Or.inl h⟩
  rintro U V (hUV | hUV)
  · exact hUV.mono fun _ _ => Or.inr
  · exact (isAsyncSubtypingRelation_asyncSubtype U V hUV).mono fun _ _ => Or.inr

/-- **Coinduction up to asynchronous subtyping.** For a relation $\mathcal{R}$ on binary session
types over a type $L$ of labels, if every pair $(T, S) \in \mathcal{R}$ satisfies the four clauses
of asynchronous subtyping with respect to the union of $\mathcal{R}$ and $\le$, then $T \le S$ for
every $(T, S) \in \mathcal{R}$. Here $T \le S$ means that some subtyping relation, a relation
each of whose pairs satisfies the four clauses with respect to it, contains $(T, S)$.

Source: derived here. -/
theorem AsyncSubtype.coind (R : BinarySessionType L → BinarySessionType L → Prop)
    (hR : ∀ T S, R T S → AsyncSubtypingClauses (fun U V => R U V ∨ AsyncSubtype U V) T S)
    {T S : BinarySessionType L} (h : R T S) : AsyncSubtype T S := by
  refine ⟨fun U V => R U V ∨ AsyncSubtype U V, ?_, Or.inl h⟩
  rintro U V (hUV | hUV)
  · exact hR U V hUV
  · exact (isAsyncSubtypingRelation_asyncSubtype U V hUV).mono fun _ _ => Or.inr

theorem isAsyncSubtypingRelation_unfoldN_eq :
    IsAsyncSubtypingRelation (L := L) (fun T S => ∃ n, unfoldN n S = T) := by
  rintro T S ⟨n, hn⟩
  refine ⟨fun hT => ⟨n, hn.trans hT⟩, fun branches hT => ?_, fun branches hT => ?_,
    fun body hT => ⟨n + 1, ?_⟩⟩
  · refine ⟨n, .hole 1, fun _ => branches, ⟨1, le_rfl, by simp [InputContext.holes]⟩,
      by simp [InputContext.fill, hn, hT], fun _ _ _ hlabel => hlabel,
      fun label T' hmem => ⟨fun _ => T', by simpa [InputContext.holes] using hmem, 0, rfl⟩⟩
  · exact ⟨n, branches, hn.trans hT, fun _ hlabel => hlabel,
      fun label S' hmem => ⟨S', hmem, 0, rfl⟩⟩
  · rw [unfoldN_succ, hn, hT]
    rfl

/-- **Unfoldings are asynchronous subtypes.** For binary session types $T$ and $S$ over a type
$L$ of labels and $n \in \mathbb{N}$, if the $n$-unfolding of $S$ is $T$, that is,
$\mathrm{unfold}^n(S) = T$, then $T \le S$, where $T \le S$ means that some subtyping relation
contains $(T, S)$. This holds whether or not the labels of the choices are pairwise distinct.

Source: derived here. -/
theorem AsyncSubtype.of_unfoldN_eq {T S : BinarySessionType L} {n : ℕ} (h : unfoldN n S = T) :
    AsyncSubtype T S :=
  ⟨_, isAsyncSubtypingRelation_unfoldN_eq, n, h⟩

/-- **Reflexivity of asynchronous subtyping.** Every binary session type $T$ over a type $L$ of
labels is an asynchronous subtype of itself, $T \le T$, whether or not the labels of its choices
are pairwise distinct; here $T \le S$ means that some subtyping relation contains $(T, S)$.

Source: derived here. -/
theorem AsyncSubtype.refl (T : BinarySessionType L) : AsyncSubtype T T :=
  AsyncSubtype.of_unfoldN_eq (n := 0) rfl

end Cslib.SessionTypes
