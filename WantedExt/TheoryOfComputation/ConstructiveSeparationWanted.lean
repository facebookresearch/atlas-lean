/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Classes

/-!
# Refuters and constructive separations

A separation `f ∉ 𝒞` is constructive when, for every algorithm `A` in `𝒞`, an efficient refuter
prints, on input `1ⁿ`, an `n`-bit string on which `A` errs, for infinitely many `n`. The refuter
may depend on `A`.

An algorithm `A` being refuted is recorded by the decision problem it computes: for a randomized
`A` with bounded probability gap, `A(x)` is the answer output with probability at least `2/3`.
The requirements on a refuter only involve the values `A(x)`, so quantifying over the algorithms
in `𝒞` amounts to quantifying over the decision problems in `𝒞`.

Refuters print strings, so they are not decision problems, and the refuter classes `P`, `BPP`
and `ZPP` are read through the machine models of the canonical classes
`MetaMathlibExt.ComplexityTheory.P`, `Cslib.Complexity.Classes.BPP` and
`Cslib.Complexity.Classes.ZPP`: a deterministic refuter is a polynomial-time computable map
(`IsPolyTime`, the predicate defining `P`), and a randomized refuter is a polynomial-time
computable map that also reads a uniformly random coin string of polynomial length, its
probabilities counted with `Set.ncard`, as in the definitions of `BPP` and of `RP` and `coRP`,
whose intersection is `ZPP`.

The wanted result `constructiveSeparation_not_mem` records that these notions certify the
separations they are named after, and that list-refuters relax refuters.

Source: L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their
Consequences", TheoretiCS 3 (2024), DOI 10.46298/theoretics.24.3, arXiv:2203.14379v5,
Definition 1.1 and Section 1.2.
-/

@[expose] public section

namespace Cslib.ConstructiveSeparationWanted

open MetaMathlibExt.ComplexityTheory

/-- **Unary input.** The unary input $1^n$ is the bitstring consisting of $n$ ones. -/
def unary (n : ℕ) : List Bool := List.replicate n true

/-- **$\mathsf{P}$-refuters.** Let $f, A : \{0,1\}^* \to \{0,1\}$. A map $R$ from bitstrings
to bitstrings is a $\mathsf{P}$-refuter for $f$ against $A$ when $R$ is computable in
deterministic polynomial time, $R(1^n)$ is a string of length $n$ for every $n$, and
$A(R(1^n)) \ne f(R(1^n))$ for infinitely many $n$.

Source: L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their
Consequences", TheoretiCS 3 (2024), arXiv:2203.14379v5, Definition 1.1. -/
def IsPRefuter (f A : DecisionProblem) (R : List Bool → List Bool) : Prop :=
  IsPolyTime R ∧
  (∀ n, (R (unary n)).length = n) ∧
  {n | A (R (unary n)) ≠ f (R (unary n))}.Infinite

/-- **$\mathsf{BPP}$-refuters.** Let $f, A : \{0,1\}^* \to \{0,1\}$. A randomized algorithm
given by a polynomial $q$ with natural-number coefficients and a map $R$ from pairs of
bitstrings to bitstrings, run on input $1^n$ with a uniformly random coin string
$r \in \{0,1\}^{q(n)}$ and printing $R(1^n, r)$, is a $\mathsf{BPP}$-refuter for $f$ against $A$
when $R$ is computable in polynomial time, $R(1^n, r)$ is a string of length $n$ for every $n$
and every $r \in \{0,1\}^{q(n)}$, and for infinitely many $n$ the printed string $x$ satisfies
$A(x) \ne f(x)$ with probability at least $2/3$, that is, for at least $\frac{2}{3} 2^{q(n)}$
coin strings $r$.

Source: L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their
Consequences", TheoretiCS 3 (2024), arXiv:2203.14379v5, Definition 1.1. -/
def IsBPPRefuter (f A : DecisionProblem) (q : Polynomial ℕ)
    (R : List Bool × List Bool → List Bool) : Prop :=
  IsPolyTime R ∧
  (∀ n, ∀ r : Fin (q.eval n) → Bool, (R (unary n, List.ofFn r)).length = n) ∧
  {n | 3 * Set.ncard {r : Fin (q.eval n) → Bool |
      A (R (unary n, List.ofFn r)) ≠ f (R (unary n, List.ofFn r))} ≥
    2 * 2 ^ (q.eval n)}.Infinite

/-- **$\mathsf{ZPP}$-refuters.** Let $f, A : \{0,1\}^* \to \{0,1\}$. A randomized algorithm
given by a polynomial $q$ with natural-number coefficients and a map $R$ from pairs of
bitstrings to pairs of a boolean and a bitstring, run on input $1^n$ with a uniformly random coin
string $r \in \{0,1\}^{q(n)}$, prints the symbol $\perp$ when the boolean of $R(1^n, r)$ is false
and prints the bitstring of $R(1^n, r)$ when that boolean is true. It is a $\mathsf{ZPP}$-refuter
for $f$ against $A$ when $R$ is computable in polynomial time, every printed bitstring on input
$1^n$ has length $n$, and for infinitely many $n$: with probability $1$, that is, for every coin
string $r$, either $\perp$ is printed or the printed string $x$ satisfies $A(x) \ne f(x)$; and
a string other than $\perp$ is printed with probability at least $2/3$, that is, for at least
$\frac{2}{3} 2^{q(n)}$ coin strings $r$.

Source: L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their
Consequences", TheoretiCS 3 (2024), arXiv:2203.14379v5, Definition 1.1. -/
def IsZPPRefuter (f A : DecisionProblem) (q : Polynomial ℕ)
    (R : List Bool × List Bool → Bool × List Bool) : Prop :=
  IsPolyTime R ∧
  (∀ n, ∀ r : Fin (q.eval n) → Bool, (R (unary n, List.ofFn r)).1 = true →
    (R (unary n, List.ofFn r)).2.length = n) ∧
  {n | (∀ r : Fin (q.eval n) → Bool, (R (unary n, List.ofFn r)).1 = true →
      A (R (unary n, List.ofFn r)).2 ≠ f (R (unary n, List.ofFn r)).2) ∧
    3 * Set.ncard {r : Fin (q.eval n) → Bool | (R (unary n, List.ofFn r)).1 = true} ≥
      2 * 2 ^ (q.eval n)}.Infinite

/-- **$\mathsf{P}$-list-refuters.** Let $f, A : \{0,1\}^* \to \{0,1\}$. A map $R$ from
bitstrings to lists of bitstrings is a $\mathsf{P}$-list-refuter for $f$ against $A$ when $R$ is
computable in deterministic polynomial time, every string in the list $R(1^n)$ has length $n$,
and for infinitely many $n$ at least one string $x$ in the list $R(1^n)$ satisfies
$A(x) \ne f(x)$. This relaxes a $\mathsf{P}$-refuter, which prints a single string.

Source: L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their
Consequences", TheoretiCS 3 (2024), arXiv:2203.14379v5, Section 1.2, before Theorem 1.7. -/
def IsPListRefuter (f A : DecisionProblem) (R : List Bool → List (List Bool)) : Prop :=
  IsPolyTime R ∧
  (∀ n, ∀ x ∈ R (unary n), x.length = n) ∧
  {n | ∃ x ∈ R (unary n), A x ≠ f x}.Infinite

/-- **Refuter classes.** The classes $\mathcal{D} \in \{\mathsf{P}, \mathsf{BPP}, \mathsf{ZPP}\}$
in which a refuter may be computable. -/
inductive RefuterClass where
  /-- Deterministic polynomial-time refuters. -/
  | P
  /-- Randomized polynomial-time refuters that succeed with probability at least `2/3`. -/
  | BPP
  /-- Randomized polynomial-time refuters that never print a wrong string and print a string
  other than `⊥` with probability at least `2/3`. -/
  | ZPP

/-- **Existence of a refuter computable in a class.** For
$\mathcal{D} \in \{\mathsf{P}, \mathsf{BPP}, \mathsf{ZPP}\}$ and
$f, A : \{0,1\}^* \to \{0,1\}$, there is a refuter for $f$ against $A$ computable in
$\mathcal{D}$ when there is a $\mathcal{D}$-refuter for $f$ against $A$.

Source: L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their
Consequences", TheoretiCS 3 (2024), arXiv:2203.14379v5, Definition 1.1. -/
def HasRefuter : RefuterClass → DecisionProblem → DecisionProblem → Prop
  | .P, f, A => ∃ R, IsPRefuter f A R
  | .BPP, f, A => ∃ q R, IsBPPRefuter f A q R
  | .ZPP, f, A => ∃ q R, IsZPPRefuter f A q R

/-- **Constructive separations.** Let $\mathcal{D} \in \{\mathsf{P}, \mathsf{BPP}, \mathsf{ZPP}\}$,
let $f : \{0,1\}^* \to \{0,1\}$, and let $\mathcal{C}$ be a complexity class. There is a
$\mathcal{D}$-constructive separation of $f \notin \mathcal{C}$ when for every algorithm $A$
computable in $\mathcal{C}$ there is a refuter for $f$ against $A$ computable in $\mathcal{D}$.
The refuter may depend on $A$.

An algorithm in $\mathcal{C}$, randomized ones having bounded probability gap, is recorded by the
decision problem $x \mapsto A(x)$ it computes, $A(x)$ being the answer output with probability
at least $2/3$; the source's typical classes $\mathcal{C}$ (such as $\mathsf{P}$,
$\mathsf{BPP}$, $\mathsf{ZPP}$, $\mathsf{NP}$, $\mathsf{PSPACE}$ or $\mathsf{EXP}$) are sets of
such decision problems, and the definition is stated here for every set of decision problems.

Source: L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their
Consequences", TheoretiCS 3 (2024), DOI 10.46298/theoretics.24.3, arXiv:2203.14379v5,
Definition 1.1. -/
def ConstructiveSeparation (D : RefuterClass) (f : DecisionProblem)
    (C : DecisionComplexityClass) : Prop :=
  ∀ A ∈ C, HasRefuter D f A

/-- **Constructive separations with list-refuters.** Let $f : \{0,1\}^* \to \{0,1\}$ and let
$\mathcal{C}$ be a complexity class. There is a $\mathsf{P}$-constructive separation of
$f \notin \mathcal{C}$ with list-refuters when for every algorithm $A$ computable in
$\mathcal{C}$ there is a $\mathsf{P}$-list-refuter for $f$ against $A$: a deterministic
polynomial-time algorithm that on input $1^n$ outputs a list of strings in $\{0,1\}^n$, at least
one of which is a counterexample, for infinitely many $n$.

Source: L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their
Consequences", TheoretiCS 3 (2024), arXiv:2203.14379v5, Section 1.2, before Theorem 1.7. -/
def ListConstructiveSeparation (f : DecisionProblem) (C : DecisionComplexityClass) : Prop :=
  ∀ A ∈ C, ∃ R, IsPListRefuter f A R

/-- **Refuters and constructive separations.** Let
$\mathcal{D} \in \{\mathsf{P}, \mathsf{BPP}, \mathsf{ZPP}\}$, let
$f : \{0,1\}^* \to \{0,1\}$ and let $\mathcal{C}$ be a complexity class. A
$\mathcal{D}$-constructive separation of $f \notin \mathcal{C}$ (`ConstructiveSeparation`: for
every algorithm $A$ computable in $\mathcal{C}$ there is a refuter for $f$ against $A$
computable in $\mathcal{D}$, namely a deterministic polynomial-time $R$ that on input $1^n$
prints $x \in \{0,1\}^n$ with $A(x) \ne f(x)$ for infinitely many $n$, for $\mathsf{P}$; a
randomized polynomial-time $R$ that on input $1^n$ prints $x \in \{0,1\}^n$ such that for
infinitely many $n$, $A(x) \ne f(x)$ with probability at least $2/3$, for $\mathsf{BPP}$; or a
randomized polynomial-time $R$ that on input $1^n$ prints $x \in \{0,1\}^n \cup \{\perp\}$ such
that for infinitely many $n$, with probability $1$ either $x = \perp$ or $A(x) \ne f(x)$, and
$x \ne \perp$ with probability at least $2/3$, for $\mathsf{ZPP}$) is a separation:
$f \notin \mathcal{C}$. Every $\mathsf{P}$-constructive separation of $f \notin \mathcal{C}$ is
one with list-refuters, which on input $1^n$ output a list of strings in $\{0,1\}^n$, at least
one of which is a counterexample (`ListConstructiveSeparation`), and a constructive separation
with list-refuters is still a separation: $f \notin \mathcal{C}$.

Source: L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their
Consequences", TheoretiCS 3 (2024) (conference version FOCS 2021),
DOI 10.46298/theoretics.24.3, arXiv:2203.14379v5, Definition 1.1 (refuters and constructive
separation, Section 1) and Section 1.2 (list-refuters, before Theorem 1.7). -/
theorem_wanted constructiveSeparation_not_mem (D : RefuterClass) (f : DecisionProblem)
    (C : DecisionComplexityClass) :
    (ConstructiveSeparation D f C → f ∉ C) ∧
    (ConstructiveSeparation .P f C → ListConstructiveSeparation f C) ∧
    (ListConstructiveSeparation f C → f ∉ C)

end Cslib.ConstructiveSeparationWanted
