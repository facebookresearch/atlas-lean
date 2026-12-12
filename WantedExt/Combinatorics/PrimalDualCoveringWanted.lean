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

noncomputable def relaxationValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ z : Fin n → ℝ,
    (∀ j, 0 ≤ z j) ∧ (∀ i, b i ≤ (A.mulVec z) i) ∧ v = c ⬝ᵥ z}

noncomputable def optimum {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ z : Fin n → ℕ,
    (∀ i, b i ≤ (A.mulVec (fun j => (z j : ℝ))) i) ∧
      v = c ⬝ᵥ (fun j => (z j : ℝ))}

/-- **Primal–dual approximation schema for covering linear programs.** An integral
nonnegative primal feasible vector and a nonnegative dual feasible vector satisfying
`α`-approximate primal and `β`-approximate dual complementary slackness satisfy
`cᵀx ≤ αβ bᵀy ≤ αβ OPT_LP ≤ αβ OPT_IP`.

The dimensions may be zero. The optimal values are the real infima of the feasible
real and natural-valued primal objective sets, respectively. These sets are nonempty
because of `x` and bounded below by zero because the costs are nonnegative.

Sources: M. X. Goemans and D. P. Williamson, “A general approximation technique for
constrained forest problems”, SIAM Journal on Computing 24(2) (1995), 296–317;
V. V. Vazirani, *Approximation Algorithms* (2001), Ch. 15, §15.1;
D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms* (2011),
§7.1, pp. 166–170. -/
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
