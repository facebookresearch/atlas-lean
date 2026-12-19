/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The Poincaré–Perron theorem for linear recurrences

For a linear recurrence with convergent coefficients and distinct-modulus limiting roots, every
solution is eventually zero or eventually nonzero with consecutive ratios tending to one of those
roots. If the coefficient of `u n` is nonzero at every index `n`, there is a basis of solutions
whose consecutive ratios tend to the individual roots.
-/

@[expose] public section

namespace WantedExt.NumberTheory.Recurrences.PoincarePerron

open Filter Polynomial
open scoped Topology

/-- **Poincaré–Perron theorem for linear recurrences.** Let $k \ge 1$ and let
$c_0(n), \dots, c_{k-1}(n)$ be complex sequences (`c j n`) with limits $c_j(n) \to c_j$
(`cLim j`). Suppose the limiting characteristic polynomial
$P(z) = z^k + c_{k-1} z^{k-1} + \dots + c_1 z + c_0$ factors as
$\prod_{i=1}^k (z - \lambda_i)$, where $\lambda_1, \dots, \lambda_k$ are
`lam 0`, …, `lam (k - 1)`, with $|\lambda_1| > |\lambda_2| > \dots > |\lambda_k| > 0$.
Let $S$ be the complex vector space of sequences $(u_n)_{n \ge 0}$ with
$u_{n+k} + \sum_{j=0}^{k-1} c_j(n)\, u_{n+j} = 0$ for every $n \ge 0$. Quotients are read
with $x / 0 = 0$. The page assumes every $\lambda_i$ nonzero; this hypothesis carries a leading
underscore (`_hlam`) because the statement holds without it: Perron's theorems allow
$\lambda_k = 0$ (§2, p. 25, and §3, p. 26), and clause 3 for $\lambda_i = 0$ follows from clause 1.

1. (Poincaré) Every $u \in S$ either has $u_n = 0$ for all large $n$, or has $u_n \ne 0$ for
   all large $n$ and $u_{n+1}/u_n \to \lambda_i$ for some $i$.
2. (Perron) If $c_0(n) \ne 0$ for every $n \ge 0$, then $S$ has a basis
   $u^{(1)}, \dots, u^{(k)}$ with $u^{(i)}_{n+1}/u^{(i)}_n \to \lambda_i$ for every $i$.
3. Every $u \in S$ with $u_{n+1}/u_n \to \lambda_i$ has $|u_n|^{1/n} \to |\lambda_i|$, where
   $|u_n|^{1/n}$ is the real power.

Sources: O. Perron, *Über einen Satz des Herrn Poincaré*, J. Reine Angew. Math. 136 (1909),
17–38, <https://doi.org/10.1515/crll.1909.136.17>: §1, pp. 17–18, states Poincaré's theorem for
convergent coefficients and roots of distinct moduli (clause 1), proved in §2, p. 21 (setting
aside the solutions that vanish from some index on) and p. 25, Eq. (11); §3, p. 26, Eq. (12),
states clause 2 for an equation whose last coefficient, $c_0(n)$ here, is nonzero for every
$n$, the general solution being a combination of the $k$ independent solutions it gives.
H. Poincaré, *Sur les équations linéaires aux différentielles ordinaires et aux différences
finies*, Amer. J. Math. 7 (1885), 203–258, <https://doi.org/10.2307/2369270>, §2, p. 213,
states the ratio limit for coefficients that are polynomials in $n$. The sources do not prove
clause 3. -/
public theorem_wanted poincare_perron_recurrence_asymptotics (k : ℕ) (hk : 0 < k)
    (c : Fin k → ℕ → ℂ) (cLim : Fin k → ℂ) (lam : Fin k → ℂ)
    (hc : ∀ j, Tendsto (c j) atTop (𝓝 (cLim j)))
    (hP : (X ^ k + ∑ j : Fin k, C (cLim j) * X ^ (j : ℕ) : ℂ[X]) = ∏ i : Fin k, (X - C (lam i)))
    (hmod : StrictAnti fun i => ‖lam i‖) (_hlam : ∀ i, lam i ≠ 0) :
    let S : Submodule ℂ (ℕ → ℂ) :=
      { carrier := {u | ∀ n, u (n + k) + ∑ j : Fin k, c j n * u (n + j) = 0}
        add_mem' := by
          intro u v hu hv n
          simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hu hv ⊢
          linear_combination hu n + hv n
        zero_mem' := by
          intro n
          simp
        smul_mem' := by
          intro a u hu n
          simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hu ⊢
          have h : ∑ j : Fin k, c j n * (a * u (n + j)) = a * ∑ j : Fin k, c j n * u (n + j) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [h]
          linear_combination a * hu n }
    (∀ u ∈ S, (∀ᶠ n in atTop, u n = 0) ∨
      ∃ i, (∀ᶠ n in atTop, u n ≠ 0) ∧ Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 (lam i))) ∧
    ((∀ n, c ⟨0, hk⟩ n ≠ 0) → ∃ b : Module.Basis (Fin k) ℂ S, ∀ i,
      Tendsto (fun n => (b i : ℕ → ℂ) (n + 1) / (b i : ℕ → ℂ) n) atTop (𝓝 (lam i))) ∧
    ∀ u ∈ S, ∀ i, Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 (lam i)) →
      Tendsto (fun n : ℕ => ‖u n‖ ^ ((1 : ℝ) / n)) atTop (𝓝 ‖lam i‖)

end WantedExt.NumberTheory.Recurrences.PoincarePerron
