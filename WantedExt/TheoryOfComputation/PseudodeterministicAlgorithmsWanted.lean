/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import WantedExt.TheoryOfComputation.SearchProblemsWanted

@[expose] public section

set_option autoImplicit false

namespace Cslib.PseudodeterministicAlgorithmsWanted

open Cslib.Complexity
open Cslib.SearchProblemsWanted (SearchRel)

/-- The evaluator `A` outputs `y` on input `x` with probability at least `2/3`,
using `m` independent uniform random bits. As in `Cslib.Complexity.Classes.BPP`,
finite random tapes are counted rather than equipped with a probability measure. -/
def OutputsWithHighProbability (A : List Bool × List Bool → List Bool)
    (x y : List Bool) (m : ℕ) : Prop :=
  3 * Set.ncard {r : Fin m → Bool | A (x, List.ofFn r) = y} ≥ 2 * 2 ^ m

/-- Pseudodeterminism for a search relation: every solvable input has a canonical
valid output attained with probability at least `2/3`. The finite random-tape bound
`randomBits` depends only on the input length; no condition is imposed on inputs
without solutions. -/
def IsPseudodeterministic (R : SearchRel) (A : List Bool × List Bool → List Bool)
    (randomBits : ℕ → ℕ) : Prop :=
  ∀ x, (∃ y, R x y = true) →
    ∃ y, R x y = true ∧ OutputsWithHighProbability A x y (randomBits x.length)

/-- A search relation has a uniform pseudodeterministic polynomial-time solver
when its evaluator is polynomial-time computable and its random-tape length is
bounded by a polynomial, padded to that polynomial's value as in BPP. -/
def HasPseudodeterministicPolyTimeSolver (R : SearchRel) : Prop :=
  ∃ p : Polynomial ℕ, ∃ A : List Bool × List Bool → List Bool,
    IsPolyTime A ∧ IsPseudodeterministic R A (fun n => p.eval n)

/-- The construction search relation for `Q`: unary inputs `1^n` have exactly
the `n`-bit strings in `Q` as solutions. -/
noncomputable def ConstructionRel (Q : Set (List Bool)) : SearchRel := by
  classical
  exact fun x y => decide (x = List.replicate x.length true ∧
    y.length = x.length ∧ y ∈ Q)

/-- An infinitely-often pseudodeterministic construction succeeds on an infinite
set of lengths, producing a canonical string of that length in `Q` with probability
at least `2/3` on unary input. Sources: Oliveira–Santhanam, STOC 2017,
doi:10.1145/3055399.3055500; Chen–Lu–Oliveira–Ren–Santhanam, FOCS 2023,
arXiv:2305.15140. -/
def IsInfinitelyOftenPseudodeterministicConstruction (Q : Set (List Bool))
    (A : List Bool × List Bool → List Bool) (randomBits : ℕ → ℕ) : Prop :=
  {n : ℕ | ∃ y, ConstructionRel Q (List.replicate n true) y = true ∧
    OutputsWithHighProbability A (List.replicate n true) y (randomBits n)}.Infinite

/-- The polynomial-time construction refinement uses one uniform polynomial-time
evaluator and one polynomial random-tape bound for all successful lengths. -/
def HasInfinitelyOftenPseudodeterministicPolyTimeConstruction (Q : Set (List Bool)) : Prop :=
  ∃ p : Polynomial ℕ, ∃ A : List Bool × List Bool → List Bool,
    IsPolyTime A ∧
      IsInfinitelyOftenPseudodeterministicConstruction Q A (fun n => p.eval n)

/-- The pseudodeterministic condition at one input; unsolvable inputs impose
no requirement. -/
def IsPseudodeterministicAt (R : SearchRel) (A : List Bool × List Bool → List Bool)
    (randomBits : ℕ → ℕ) (x : List Bool) : Prop :=
  (∃ y, R x y = true) →
    ∃ y, R x y = true ∧ OutputsWithHighProbability A x y (randomBits x.length)

/-- **Pseudodeterministic algorithms for search problems (Gat–Goldwasser).**
Pseudodeterminism is equivalent to having exactly one valid output with probability
at least `2/3` at every solvable input. The output is determined by the evaluator:
two distinct outputs cannot both have probability greater than `1/2`.

The conjuncts also characterize polynomial-time solving, identify construction
solutions on unary input `1^n`, and identify infinitely-often construction with
the same per-input search condition on an infinite set of solvable lengths.
Equivalently, infinitely many lengths have a unique canonical construction output.
The polynomial-time construction refinement uses one uniform evaluator and one
polynomial random-tape bound for all successful lengths.

We use BPP's finite uniform random-tape convention. Polynomially bounded tapes
are padded to the polynomial bound. The explicit solvability condition excludes
vacuous success at lengths where the property has no strings. No totality or
FNP assumption is imposed.

Sources: O. Goldreich, S. Goldwasser and D. Ron, "On the Possibilities and
Limitations of Pseudodeterministic Algorithms", ITCS 2013,
doi:10.1145/2422436.2422453, crediting the notion to Gat and Goldwasser;
I. C. Oliveira and R. Santhanam, "Pseudodeterministic Constructions in
Subexponential Time", STOC 2017, doi:10.1145/3055399.3055500;
L. Chen, Z. Lu, I. C. Oliveira, H. Ren and R. Santhanam, "Polynomial-Time
Pseudodeterministic Construction of Primes", FOCS 2023, arXiv:2305.15140. -/
public theorem_wanted pseudodeterministic_iff_canonical_solution (R : SearchRel)
    (A : List Bool × List Bool → List Bool) (randomBits : ℕ → ℕ)
    (Q : Set (List Bool)) :
    (IsPseudodeterministic R A randomBits ↔
      ∀ x, (∃ y, R x y = true) →
        ∃! y, R x y = true ∧
          OutputsWithHighProbability A x y (randomBits x.length)) ∧
    (HasPseudodeterministicPolyTimeSolver R ↔
      ∃ p : Polynomial ℕ, ∃ B : List Bool × List Bool → List Bool,
        IsPolyTime B ∧ ∀ x, (∃ y, R x y = true) →
          ∃! y, R x y = true ∧
            OutputsWithHighProbability B x y (p.eval x.length)) ∧
    (∀ (n : ℕ) (y : List Bool),
      ConstructionRel Q (List.replicate n true) y = true ↔
        y.length = n ∧ y ∈ Q) ∧
    (IsInfinitelyOftenPseudodeterministicConstruction Q A randomBits ↔
      {n : ℕ |
        (∃ y, ConstructionRel Q (List.replicate n true) y = true) ∧
          IsPseudodeterministicAt (ConstructionRel Q) A randomBits
            (List.replicate n true)}.Infinite) ∧
    (IsInfinitelyOftenPseudodeterministicConstruction Q A randomBits ↔
      {n : ℕ | ∃! y, (y.length = n ∧ y ∈ Q) ∧
        OutputsWithHighProbability A (List.replicate n true) y
          (randomBits n)}.Infinite) ∧
    (HasInfinitelyOftenPseudodeterministicPolyTimeConstruction Q ↔
      ∃ p : Polynomial ℕ, ∃ B : List Bool × List Bool → List Bool,
        IsPolyTime B ∧
          {n : ℕ | ∃! y, (y.length = n ∧ y ∈ Q) ∧
            OutputsWithHighProbability B (List.replicate n true) y
              (p.eval n)}.Infinite)

end Cslib.PseudodeterministicAlgorithmsWanted
