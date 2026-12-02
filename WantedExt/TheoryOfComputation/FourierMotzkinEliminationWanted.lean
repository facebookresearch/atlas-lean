/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Matrix.Mul

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.FourierMotzkin

open scoped Matrix

/-- Solutions of the system `A x ≤ b` over `ℚ`. -/
def Satisfies {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x : Fin n → ℚ) : Prop :=
  ∀ i, (A *ᵥ x) i ≤ b i

/-- The part of row `i` not involving variable `j`: `(A x) i - A i j * x j`. -/
def rowRest {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n)
    (x : Fin n → ℚ) : ℚ :=
  (A *ᵥ x) i - A i j * x j

/-- The upper bound `uₖ(x')` on `x j` from a row with positive `x j`-coefficient,
obtained by scaling the row to the form `x j ≤ uₖ(x')`. -/
def upperBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (k : Fin m) (j : Fin n) (x : Fin n → ℚ) : ℚ :=
  (b k - rowRest A k j x) / A k j

/-- The lower bound `ℓₘ(x')` on `x j` from a row with negative `x j`-coefficient,
obtained by scaling the row to the form `ℓₘ(x') ≤ x j`. -/
def lowerBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (l : Fin m) (j : Fin n) (x : Fin n → ℚ) : ℚ :=
  (b l - rowRest A l j x) / A l j

/-- The system after eliminating variable `j`: the rows with zero `x j`-coefficient,
together with `ℓₘ(x') ≤ uₖ(x')` for every lower-bound/upper-bound pair. -/
def Eliminated {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (x : Fin n → ℚ) : Prop :=
  (∀ i, A i j = 0 → (A *ᵥ x) i ≤ b i) ∧
    ∀ k l, 0 < A k j → A l j < 0 → lowerBound A b l j x ≤ upperBound A b k j x

/-- **Fourier–Motzkin elimination.** Let `A x ≤ b` be a finite system of linear
inequalities over `ℚ` in variables indexed by `Fin n`, and `j` an index.
Partition the rows by the sign of the coefficient of `x j`: keep the rows with
`A i j = 0` as inequalities not involving `x j`, scale each row `k` with
`0 < A k j` to `x j ≤ upperBound A b k j x'`, and each row `l` with
`A l j < 0` to `lowerBound A b l j x' ≤ x j`. The eliminated system holds of
`x'` if and only if `x'` extends, by some value at `j`, to a solution of
`A x ≤ b`. Hence the eliminated system has a rational solution in the remaining
variables if and only if `A x ≤ b` has a rational solution, and its solutions
are exactly the projections (off coordinate `j`) of the solutions of `A x ≤ b`.
Finiteness of the system is via `Fin`-indexed rows and variables.

Sources: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986;
M. Lavrov, "Lecture 20: Fourier–Motzkin elimination", Math 482 lecture notes,
University of Illinois, 2020, Section 2,
<https://misha.fish/archive/docs/482-spring-2020/lecture20.pdf>;
D. Kroening and O. Strichman, _Decision Procedures: An Algorithmic Point of
View_, 2nd ed., Springer, 2016; the authors' course slides for Part V,
"Fourier-Motzkin variable elimination",
<https://www.decision-procedures.org/slides/linear-fourier_motzkin.pdf>. -/
public theorem_wanted fourier_motzkin_elimination {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (j : Fin n) :
    ∀ x' : Fin n → ℚ,
      Eliminated A b j x' ↔ ∃ t : ℚ, Satisfies A b (Function.update x' j t)

end WantedExt.FourierMotzkin
