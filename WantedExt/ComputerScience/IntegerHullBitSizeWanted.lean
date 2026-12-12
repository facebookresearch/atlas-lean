/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Order.Bounds.Defs

/-!
# Integer hulls and bit sizes of polyhedra

A rational polyhedron in `ℚ^n` is the solution set of a finite system `A x ≤ b` of rational
inequalities, and its integer hull is the convex hull of its integer points. The bit sizes of
integers, rationals, vectors and inequalities follow Schrijver. The facet and vertex sizes of a
polyhedron are the least bit budgets of an inequality description and of a generator
representation, with integer generators for integer polyhedra. The wanted result says that the
integer hull of a rational polyhedron is again a rational polyhedron, that the rational bit size
agrees with the lowest-terms convention, and that both least budgets exist and are attained.

## References

* Amir M. Ben-Amram and Samir Genaim, *Ranking Functions for Linear-Constraint Loops*,
  Journal of the ACM 61(4), Article 26, 2014, §2.1. https://doi.org/10.1145/2629488
* Alexander Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, §2.1.
-/

@[expose] public section

open scoped Matrix Pointwise

namespace Cslib.Semantics.LinearLoop

variable {n : ℕ}

/-- **Integer points.** The points of `ℚ^n` all of whose coordinates are integers, that is, the
image of `ℤ^n` under the coordinatewise embedding. -/
def integerPoints (n : ℕ) : Set (Fin n → ℚ) :=
  Set.range fun z : Fin n → ℤ ↦ fun i ↦ (z i : ℚ)

/-- **Rational polyhedron.** A set `P ⊆ ℚ^n` is a rational polyhedron when it is the solution set
of a finite system `A x ≤ b` (componentwise) with rational `A` and `b`; a system with no rows
describes all of `ℚ^n`. See Ben-Amram and Genaim, §2.1. -/
def IsRationalPolyhedron (P : Set (Fin n → ℚ)) : Prop :=
  ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ), P = {x | A *ᵥ x ≤ b}

/-- **Integer hull.** The integer hull `P_I = conv(P ∩ ℤ^n)` of `P ⊆ ℚ^n`, the convex hull over
`ℚ` of the integer points of `P`. Ben-Amram and Genaim define the integer hull of a rational
polyhedron `P ⊆ ℚ^n`. See Ben-Amram and Genaim, §2.1. -/
def integerHull (P : Set (Fin n → ℚ)) : Set (Fin n → ℚ) :=
  convexHull ℚ (P ∩ integerPoints n)

/-- **Integer polyhedron.** A rational polyhedron equal to its integer hull, `P = P_I`
(Schrijver, §16.3, calls it integral). -/
def IsIntegerPolyhedron (P : Set (Fin n → ℚ)) : Prop :=
  IsRationalPolyhedron P ∧ integerHull P = P

/-- **Bit size of an integer.** `‖x‖ = 1 + ⌈log₂(|x| + 1)⌉`: one sign bit plus the binary length
of `|x|`, so `‖0‖ = 1`. Here `Nat.clog 2 k` is `⌈log₂ k⌉`. See Ben-Amram and Genaim, §2.1, and
Schrijver, §2.1. -/
def intBitSize (x : ℤ) : ℕ :=
  1 + Nat.clog 2 (x.natAbs + 1)

/-- **Bit size of a rational.** An integer `r` has its integer bit size; a non-integer `r = p / q`
in lowest terms with `q ≥ 1` has `‖r‖ = 1 + ⌈log₂(|p| + 1)⌉ + ⌈log₂(q + 1)⌉`. Lean's `Rat.num`
and `Rat.den` are the reduced numerator and positive denominator. See Ben-Amram and Genaim, §2.1,
and Schrijver, §2.1. -/
def ratBitSize (r : ℚ) : ℕ :=
  if r.den = 1 then intBitSize r.num
  else 1 + Nat.clog 2 (r.num.natAbs + 1) + Nat.clog 2 (r.den + 1)

/-- **Bit size of a vector.** For `a ∈ ℚ^n`, `‖a‖ = n + ∑ᵢ ‖aᵢ‖`. See Ben-Amram and Genaim,
§2.1. -/
def vecBitSize (a : Fin n → ℚ) : ℕ :=
  n + ∑ i, ratBitSize (a i)

/-- **Bit size of an inequality.** The inequality `a ⬝ x ≤ c` with `a ∈ ℚ^n` and `c ∈ ℚ` has
size `1 + ‖c‖ + ‖a‖`. See Ben-Amram and Genaim, §2.1. -/
def ineqBitSize (a : Fin n → ℚ) (c : ℚ) : ℕ :=
  1 + ratBitSize c + vecBitSize a

/-- **Facet size.** `‖P‖_f` is the least `φ ≥ n` such that `P = {x | A x ≤ b}` for a finite
rational system each of whose inequalities `Aᵢ ⬝ x ≤ bᵢ` has bit size at most `φ`. For a set that
is not a rational polyhedron no such `φ` exists, and the value is the junk value `0`. See
Ben-Amram and Genaim, §2.1. -/
noncomputable def facetSize (P : Set (Fin n → ℚ)) : ℕ :=
  sInf {φ | n ≤ φ ∧ ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    P = {x | A *ᵥ x ≤ b} ∧ ∀ i, ineqBitSize (A i) (b i) ≤ φ}

/-- **Vertex size.** `‖P‖_v` is the least `ψ ≥ n` such that
`P = conv{x₁, …, x_k} + cone{y₁, …, y_l}` (the convex hull of the `xᵢ` plus the cone of all
nonnegative rational combinations of the `yⱼ`) with every `xᵢ` and every `yⱼ` of bit size at most
`ψ`; when `P` is an integer polyhedron (`P = P_I`), the generators `xᵢ` and `yⱼ` are required to
be integer vectors.
The empty generator representation (`k = l = 0`) describes `∅`, so `‖∅‖_v = n`. For a set with no
such representation the value is the junk value `0`. See Ben-Amram and Genaim, §2.1. -/
noncomputable def vertexSize (P : Set (Fin n → ℚ)) : ℕ :=
  sInf {ψ | n ≤ ψ ∧ ∃ (k l : ℕ) (x : Fin k → Fin n → ℚ) (y : Fin l → Fin n → ℚ),
    P = convexHull ℚ (Set.range x) + (PointedCone.hull ℚ (Set.range y) : Set (Fin n → ℚ)) ∧
    (∀ i, vecBitSize (x i) ≤ ψ) ∧ (∀ j, vecBitSize (y j) ≤ ψ) ∧
    (IsIntegerPolyhedron P → (∀ i, x i ∈ integerPoints n) ∧ ∀ j, y j ∈ integerPoints n)}

/-- **Integer hulls and bit sizes of polyhedra.** Let `P ⊆ ℚ^n` be a rational polyhedron.

1. Its integer hull `P_I = conv(P ∩ ℤ^n)` is again a rational polyhedron.
2. The bit size of a rational `r` is the integer bit size `1 + ⌈log₂(|r| + 1)⌉` when `r` is an
   integer, and `1 + ⌈log₂(|p| + 1)⌉ + ⌈log₂(q + 1)⌉` when `r = p / q` in lowest terms with
   `q ≥ 2` (a non-integer). Vectors and inequalities have sizes `n + ∑ᵢ ‖aᵢ‖` and
   `1 + ‖c‖ + ‖a‖` (`vecBitSize`, `ineqBitSize`).
3. The facet size `‖P‖_f` is the least `φ ≥ n` such that `P = {x | A x ≤ b}` for a finite rational
   system each of whose inequalities has bit size at most `φ`; in particular such a budget exists.
4. The vertex size `‖P‖_v` is the least `ψ ≥ n` such that
   `P = conv{x₁, …, x_k} + cone{y₁, …, y_l}` with every `xᵢ` and `yⱼ` of bit size at most `ψ`, the
   generators being integer vectors when `P` is an integer polyhedron; in particular such a
   representation exists (finite generation of rational polyhedra, with integer generators for
   integer polyhedra).

Existence in items 3 and 4 is the source's implicit condition that these least sizes are well
defined for every rational polyhedron.

Source: A. M. Ben-Amram and S. Genaim, *Ranking Functions for Linear-Constraint Loops*, Journal
of the ACM 61(4), Article 26, 2014, §2.1, following A. Schrijver, *Theory of Linear and Integer
Programming*, Wiley, 1986, §2.1 (sizes), §8.9 (finite generation) and §16.2 (the integer hull is
a polyhedron). -/
public theorem_wanted isRationalPolyhedron_integerHull_and_isLeast_sizes
    (P : Set (Fin n → ℚ)) (hP : IsRationalPolyhedron P) :
    IsRationalPolyhedron (integerHull P) ∧
    (∀ z : ℤ, ratBitSize (z : ℚ) = intBitSize z) ∧
    (∀ (p : ℤ) (q : ℕ), 2 ≤ q → p.natAbs.Coprime q →
      ratBitSize ((p : ℚ) / q) = 1 + Nat.clog 2 (p.natAbs + 1) + Nat.clog 2 (q + 1)) ∧
    IsLeast {φ | n ≤ φ ∧ ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
        P = {x | A *ᵥ x ≤ b} ∧ ∀ i, ineqBitSize (A i) (b i) ≤ φ}
      (facetSize P) ∧
    IsLeast {ψ | n ≤ ψ ∧ ∃ (k l : ℕ) (x : Fin k → Fin n → ℚ) (y : Fin l → Fin n → ℚ),
        P = convexHull ℚ (Set.range x) + (PointedCone.hull ℚ (Set.range y) : Set (Fin n → ℚ)) ∧
        (∀ i, vecBitSize (x i) ≤ ψ) ∧ (∀ j, vecBitSize (y j) ≤ ψ) ∧
        (IsIntegerPolyhedron P → (∀ i, x i ∈ integerPoints n) ∧ ∀ j, y j ∈ integerPoints n)}
      (vertexSize P)

end Cslib.Semantics.LinearLoop
