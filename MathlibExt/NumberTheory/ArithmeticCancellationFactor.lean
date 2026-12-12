/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Instances.Nat

/-!
# The arithmetic cancellation factor

The arithmetic cancellation factor of hypergeometric constructions of linear forms in zeta values
is a product of prime powers over the primes in a range $\sqrt{m_0 n} < p \le m_3 n$, the exponent
of $p$ being a periodic step function evaluated at $n/p$.

## Main definitions

`MathlibExt.NumberTheory.ArithmeticCancellationFactorWanted.arithmeticCancellationFactor`: the
factor $\Phi_n$, given with the proof that it is a positive integer equal to its defining product.
Each factor is a power of a prime, so the product is positive.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ArithmeticCancellationFactorWanted

open scoped BigOperators

open scoped Classical in
/-- **Arithmetic cancellation factor as a product over primes.** For real constants $m_0 > 0$ and
$m_3 \ge 1$, a positive integer $n$, and a $1$-periodic, right-continuous step
function $\phi : \mathbb R \to \mathbb N$ vanishing on $[0, \delta)$ for some
$\delta > 0$, the arithmetic cancellation factor is the positive integer

$$\Phi_n = \prod_{\substack{p \text{ prime} \\\sqrt{m_0 n} < p \le m_3 n}}
  p^{\phi(n/p)}.$$

Here piecewise constancy means a finite subdivision
$0 = a_0 < \cdots < a_k = 1$ on whose half-open intervals
$[a_i, a_{i+1})$ the function is constant. Division in $n/p$ is real, and
an empty product is $1$.

Source: W. Zudilin, *Arithmetic of linear forms involving odd zeta values*,
Journal de Théorie des Nombres de Bordeaux 16 (2004), no. 1, pp. 251–291,
§5 equation (5.6) and §8 equation (8.8),
<https://doi.org/10.5802/jtnb.447>, <https://arxiv.org/abs/math/0206176v2>. Formula (5.6) uses an
exponent defined by a maximum over a permutation orbit; (8.8)–(8.9) give a related product with a
minimum over pole indices. The definition above abstracts the choice of exponent.

Source: G. Rhin and C. Viola, *The group structure for $\zeta(3)$*,
Acta Arithmetica 97 (2001), no. 3, pp. 269–293, §5,
<https://doi.org/10.4064/aa97-3-6>. -/
@[nolint unusedArguments]
noncomputable def arithmeticCancellationFactor (m₀ m₃ : ℝ) (φ : ℝ → ℕ) (n : ℕ)
    (_hm₀ : 0 < m₀) (_hm₃ : 1 ≤ m₃) (_hn : 0 < n)
    (_hperiodic : Function.Periodic φ 1)
    (_hright : ∀ x : ℝ, ContinuousWithinAt φ (Set.Ici x) x)
    (_hstep : ∃ k : ℕ, ∃ a : Fin (k + 1) → ℝ,
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last k) = 1 ∧
        ∀ i : Fin k, ∀ x ∈ Set.Ico (a i.castSucc) (a i.succ), φ x = φ (a i.castSucc))
    (_hzero : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ico 0 δ, φ x = 0) :
    {Φ : ℕ // 0 < Φ ∧
      Φ = ∏ p ∈ (Finset.Icc 0 ⌊m₃ * (n : ℝ)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.sqrt (m₀ * (n : ℝ)) < (p : ℝ)),
        p ^ φ ((n : ℝ) / (p : ℝ))} :=
  ⟨∏ p ∈ (Finset.Icc 0 ⌊m₃ * (n : ℝ)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ Real.sqrt (m₀ * (n : ℝ)) < (p : ℝ)),
      p ^ φ ((n : ℝ) / (p : ℝ)),
    Finset.prod_pos fun _ hp => pow_pos (Finset.mem_filter.1 hp).2.1.pos _, rfl⟩

end MathlibExt.NumberTheory.ArithmeticCancellationFactorWanted
