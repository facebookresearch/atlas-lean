/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Smooth-number counting function `Ψ(x, y)`

For real `x ≥ 1` and `y ≥ 1`, the smooth-number (or friable-number) counting function `Ψ(x, y)`
counts the positive integers `n ≤ x` whose largest prime factor is at most `y`.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import WantedExt.NumberTheory.SmoothNumberGapsInfinitePrimesErdosProblem240Wanted

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.SmoothNumberCountingFunctionPsiWanted

open MathlibExt.NumberTheory.SmoothNumberGapsInfinitePrimesErdosProblem240Wanted

open scoped Classical in
/-- **Smooth-number counting function $\Psi(x, y)$.** For real numbers $x \ge 1$ and $y \ge 1$,
$\Psi(x, y)$ is the number of integers $n$ in $[1, x]$ whose largest prime factor $P^+(n)$ is at
most $y$ (with the convention $P^+(1) = 1$), i.e. the integers $n \le x$ that are smooth over the
set of primes $P = \{p \text{ prime} : p \le y\}$:
$$\Psi(x, y) = \#\{n : 1 \le n \le x,\ P^+(n) \le y\}.$$

Sources: A. Hildebrand and G. Tenenbaum, *Integers without large prime factors*,
J. Théor. Nombres Bordeaux 5 (1993), no. 2, 411–484, §0 (Introduction), p. 412,
<https://doi.org/10.5802/jtnb.101>; G. Tenenbaum, *Introduction to Analytic and Probabilistic
Number Theory*, 3rd ed., AMS Graduate Studies in Mathematics 163 (2015), Chapter III.5,
Section 5.1, p. 512, <https://doi.org/10.1090/gsm/163>. -/
def_wanted smoothNumberCountingPsi (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    {Ψ : ℕ // Ψ = ((Finset.Icc 1 ⌊x⌋₊).filter
      (fun n => IsSmoothOver {p : ℕ | p.Prime ∧ (p : ℝ) ≤ y} n)).card}

end MathlibExt.NumberTheory.SmoothNumberCountingFunctionPsiWanted
