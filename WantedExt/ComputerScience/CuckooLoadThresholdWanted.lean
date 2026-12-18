/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.DAryCuckooHashing
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Probability.UniformOn

/-!
# Sharp load thresholds for d-ary cuckoo hashing

A target statement for offline $d$-ary cuckoo hashing in which every key has $d$ distinct
candidate slots drawn uniformly at random: for $d \ge 3$ and for $d = 2$, the load factor below
which all keys can be placed with probability tending to $1$, and above which, with probability
tending to $1$, they cannot. The numerical values of the thresholds for three and four hash
functions are proved in `CSLibExt/Algorithms/Lean/DataStructures/CuckooLoadThreshold.lean`.

## References

* [N. Fountoulakis and K. Panagiotou, *Sharp Load Thresholds for Cuckoo Hashing*
  (arXiv:0910.5147v1)][fountoulakis2009sharp]
-/

open Filter Topology ProbabilityTheory

namespace Cslib.Algorithms.Lean.DAryCuckooHashing

/-- **Sharp load thresholds for $d$-ary cuckoo hashing.** For natural numbers $d$, $n$ and $m$,
consider $n$ keys numbered $0, \dots, n - 1$ and a table of $m$ slots numbered $0, \dots, m - 1$.
Draw a $d$-tuple $(h_1, \dots, h_d)$ of maps from the keys to the slots uniformly at random from
the tuples in which, for every key $x$, the slots $h_1(x), \dots, h_d(x)$ are pairwise distinct;
when $n \ge 1$ and $m < d$ there is no such tuple, and every probability below is then $0$. A valid
assignment is an injective map $a$ from the keys to the slots with
$a(x) \in \{h_1(x), \dots, h_d(x)\}$ for every key $x$. For a real number $c \ge 0$, the table of
$m$ slots receives $n = \lfloor cm \rfloor$ keys. Write $e^{t}$ for the real exponential function.

Let $d \ge 3$. There is exactly one real number $\xi > 0$ with

$$d = \frac{\xi (e^{\xi} - 1)}{e^{\xi} - 1 - \xi}.$$

For every real number $\xi > 0$ satisfying this equation, set

$$c_d^* = \frac{\xi}{d\,(1 - e^{-\xi})^{d - 1}}.$$

Then for every real number $c$ with $0 \le c < c_d^*$, the probability that a valid assignment
exists tends to $1$ as $m \to \infty$, and for every real number $c > c_d^*$, the probability
that no valid assignment exists tends to $1$ as $m \to \infty$.

Let $d = 2$. For every real number $c$ with $0 \le c < 1/2$, the probability that a valid
assignment exists tends to $1$ as $m \to \infty$, and for every real number $c > 1/2$, the
probability that no valid assignment exists tends to $1$ as $m \to \infty$.

Source: [N. Fountoulakis and K. Panagiotou, *Sharp Load Thresholds for Cuckoo Hashing*
(arXiv:0910.5147v1, §1, p. 2, and Theorem 1.1, pp. 2–3)][fountoulakis2009sharp]: the model with
distinct candidate slots, the $\lfloor cm \rfloor$ keys of (1.1), the equation and the
uniqueness of its root, and both thresholds, the one for $d = 2$ on p. 2. -/
public theorem_wanted sharp_load_threshold :
    (∀ d : ℕ, 3 ≤ d →
      (∃! ξ : ℝ, 0 < ξ ∧ (d : ℝ) = ξ * (Real.exp ξ - 1) / (Real.exp ξ - 1 - ξ)) ∧
      ∀ ξ : ℝ, 0 < ξ → (d : ℝ) = ξ * (Real.exp ξ - 1) / (Real.exp ξ - 1 - ξ) →
        (∀ c : ℝ, 0 ≤ c → c < ξ / (d * (1 - Real.exp (-ξ)) ^ (d - 1)) →
          Tendsto (fun m : ℕ => uniformOn
              {h : Fin d → Fin ⌊c * m⌋₊ → Fin m | ∀ x, Function.Injective fun i => h i x}
              {h | ∃ a, IsAssignment Finset.univ h a}) atTop (𝓝 1)) ∧
        ∀ c : ℝ, ξ / (d * (1 - Real.exp (-ξ)) ^ (d - 1)) < c →
          Tendsto (fun m : ℕ => uniformOn
              {h : Fin d → Fin ⌊c * m⌋₊ → Fin m | ∀ x, Function.Injective fun i => h i x}
              {h | ¬∃ a, IsAssignment Finset.univ h a}) atTop (𝓝 1)) ∧
    (∀ c : ℝ, 0 ≤ c → c < 1 / 2 →
      Tendsto (fun m : ℕ => uniformOn
          {h : Fin 2 → Fin ⌊c * m⌋₊ → Fin m | ∀ x, Function.Injective fun i => h i x}
          {h | ∃ a, IsAssignment Finset.univ h a}) atTop (𝓝 1)) ∧
    ∀ c : ℝ, 1 / 2 < c →
      Tendsto (fun m : ℕ => uniformOn
          {h : Fin 2 → Fin ⌊c * m⌋₊ → Fin m | ∀ x, Function.Injective fun i => h i x}
          {h | ¬∃ a, IsAssignment Finset.univ h a}) atTop (𝓝 1)

end Cslib.Algorithms.Lean.DAryCuckooHashing
