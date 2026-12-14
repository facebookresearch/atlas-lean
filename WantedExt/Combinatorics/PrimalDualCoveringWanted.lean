/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace Combinatorics.CoveringLP

open scoped Matrix

/-- **Value of a covering linear program.** For $A\in\mathbb R^{m\times n}$, $b\in\mathbb R^m$ and
$c\in\mathbb R^n$, the infimum $\inf\{c^\top z : z\in\mathbb R^n,\ z\ge0,\ Az\ge b\}$, taken to be
$0$ when this set of values is empty or unbounded below.

Source: V. V. Vazirani, *Approximation Algorithms* (2001), Ch. 15, §15.1. -/
noncomputable def relaxationValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ z : Fin n → ℝ,
    (∀ j, 0 ≤ z j) ∧ (∀ i, b i ≤ (A.mulVec z) i) ∧ v = c ⬝ᵥ z}

/-- **Value of a covering integer program.** For $A\in\mathbb R^{m\times n}$, $b\in\mathbb R^m$ and
$c\in\mathbb R^n$, the infimum $\inf\{c^\top z : z\in\mathbb Z^n_{\ge0},\ Az\ge b\}$, taken to be
$0$ when this set of values is empty or unbounded below.

Source: V. V. Vazirani, *Approximation Algorithms* (2001), Ch. 15, §15.1. -/
noncomputable def optimum {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ z : Fin n → ℕ,
    (∀ i, b i ≤ (A.mulVec (fun j => (z j : ℝ))) i) ∧
      v = c ⬝ᵥ (fun j => (z j : ℝ))}

/-- **Primal–dual approximation schema for covering linear programs.** Let
`A : Matrix (Fin m) (Fin n) ℝ`, `b : Fin m → ℝ`, and `c : Fin n → ℝ` satisfy
`0 ≤ A i j`, `0 ≤ b i`, and `0 ≤ c j` for every `i` and `j`. Let `α β : ℝ` satisfy
`1 ≤ α` and `1 ≤ β`, and let `x : Fin n → ℕ` satisfy `A x ≥ b`, with `x` cast
entrywise to `ℝ`. Let `y : Fin m → ℝ` satisfy `y ≥ 0` and `Aᵀ y ≤ c`.
Assume `α`-approximate primal complementary slackness:
`c j / α ≤ (Aᵀ y) j ≤ c j` whenever `0 < x j`, and `β`-approximate dual
complementary slackness: `b i ≤ (A x) i ≤ β * b i` whenever `0 < y i`.
Then `cᵀx ≤ αβ bᵀy ≤ αβ OPT_LP ≤ αβ OPT_IP`.

The dimensions may be zero. The optimal values are the real infima of the feasible
real and natural-valued primal objective sets, respectively. These sets are nonempty
because of `x` and bounded below by zero because the costs are nonnegative.

Sources: V. V. Vazirani, *Approximation Algorithms* (2001), Ch. 15, §15.1, for the
statement; D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(2011), §7.1, pp. 161–164, for the set-cover case; M. X. Goemans and D. P. Williamson,
“A general approximation technique for constrained forest problems”, SIAM Journal on
Computing 24(2) (1995), 296–317, Theorem 2.4, for the constrained-forest instance of the
chain. -/
public theorem_wanted primalDual_guarantee {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j)
    (α β : ℝ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (x : Fin n → ℕ) (y : Fin m → ℝ)
    (hAx : ∀ i, b i ≤ (A.mulVec (fun j => (x j : ℝ))) i)
    (hy : ∀ i, 0 ≤ y i) (hAty : ∀ j, (Aᵀ.mulVec y) j ≤ c j)
    (hprimalCS : ∀ j, 0 < x j →
      c j / α ≤ (Aᵀ.mulVec y) j ∧ (Aᵀ.mulVec y) j ≤ c j)
    (hdualCS : ∀ i, 0 < y i →
      b i ≤ (A.mulVec (fun j => (x j : ℝ))) i ∧
        (A.mulVec (fun j => (x j : ℝ))) i ≤ β * b i) :
    c ⬝ᵥ (fun j => (x j : ℝ)) ≤ (α * β) * (b ⬝ᵥ y) ∧
    (α * β) * (b ⬝ᵥ y) ≤ (α * β) * relaxationValue A b c ∧
    (α * β) * relaxationValue A b c ≤ (α * β) * optimum A b c

end Combinatorics.CoveringLP
