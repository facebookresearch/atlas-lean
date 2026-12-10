/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Selection
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Protected polymorphism in the finite-niche Levene model

The same two-allele frequency vector `(p, 1 - p)` enters every niche. The model pools the
post-selection frequencies of allele `0`, using `Selection.diploidSelect` or `Selection.select`
within each niche and fixed weights `c` across niches. With positive niche weights summing to one,
and positive genotype viabilities measured relative to the heterozygote, whose viability is one,
the slope of the pooled map at fixation of either homozygote is the reciprocal of the weighted
harmonic mean of that homozygote's viabilities.

Source: J. Felsenstein, *Theoretical Evolutionary Genetics* (December 2019), §IV.10,
“The Levene Model: High Migration”, pp. 196–198, equations (IV-42)–(IV-46) and the remarks on
weighted harmonic means on pp. 197–198. <https://felsenst.github.io/pgbook/pgbook.pdf>
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace MathlibExt.Biology.PopulationGenetics.Levene

/-- **Protected polymorphism in the Levene model.** Consider finitely many niches $i$ with
weights $c_i > 0$ and $\sum_i c_i = 1$. In the diploid model the genotypes $AA$, $Aa$ and $aa$
have viabilities $w_i$, $1$ and $v_i$ in niche $i$, with $w_i, v_i > 0$, and the frequency $p$ of
$A$ in the common mating pool becomes

$$F(p) = \sum_i c_i \, \frac{p^2 w_i + p(1 - p)}{p^2 w_i + 2p(1 - p) + (1 - p)^2 v_i}.$$

Then $F(0) = 0$, $F(1) = 1$, $F'(0) = \sum_i c_i / v_i$ and $F'(1) = \sum_i c_i / w_i$. If
$\sum_i c_i / v_i > 1$, then $F(p) > p$ for all sufficiently small $p > 0$; if
$\sum_i c_i / w_i > 1$, then $F(p) < p$ for all $p < 1$ close enough to $1$; if both hold, $F$
has a fixed point in $(0, 1)$. If $\sum_i c_i / v_i < 1$, the iterates of $F$ from every
$p \in [0, 1]$ close enough to $0$ converge to $0$; likewise at $1$ when $\sum_i c_i / w_i < 1$.

In the haploid model the types $A$ and $a$ have viabilities in the ratio $a_i : 1$ in niche $i$,
with $a_i > 0$, and $p$ becomes $H(p) = \sum_i c_i \, p a_i / (p a_i + 1 - p)$. On $[0, 1]$, $H$
is the diploid map with $w_i = a_i$ and $v_i = 1 / a_i$, and for $p \in [0, 1]$ the haploid map
with viabilities $1 / a_i$ takes $1 - p$ to $1 - H(p)$, which is the exchange of the two types.
Write $m_1 = \sum_i c_i a_i$, $m_2 = \sum_i c_i a_i^2$ and $r = \sum_i c_i / a_i$. Then
$H'(0) = m_1$ and $H'(1) = r$; $H(p) > p$ for all sufficiently small $p > 0$ if and only if
$m_1 > 1$; $H(p) < p$ for all $p < 1$ close enough to $1$ if and only if $r > 1$;
$H(p) = m_1 p - p^2 \sum_i c_i a_i (a_i - 1) + O(p^3)$ as $p \to 0$; and $m_1^2 \le m_2$. If
every $a_i = 1$, then $H$ is the identity on $[0, 1]$. If $m_1 = 1$, then
$H(p) - p = -(m_2 - 1) p^2 + O(p^3)$ as $p \to 0$, $m_2 = 1$ exactly when every $a_i = 1$, and
otherwise $H(p) < p$ for all sufficiently small $p > 0$.

Source: J. Felsenstein, *Theoretical Evolutionary Genetics* (December 2019), §IV.10: the
diploid map is (IV-42)–(IV-43) on p. 196, and the endpoint conditions are (IV-44)–(IV-46) on
p. 197. The source gives the haploid model only through a numerical example (p. 198) and the remark
that haploid dynamics are those of diploids with geometric fitnesses (pp. 198–199). The source
does not prove the interior fixed point, the convergence of iterates at the endpoints, or the
haploid clauses. -/
theorem_wanted protected_polymorphism {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (hc : ∀ i, 0 < c i) (hc_sum : ∑ i, c i = 1) :
    let freq (p : ℝ) := ![p, 1 - p]
    let diploid (w v : ι → ℝ) (p : ℝ) :=
      ∑ i, c i * Selection.diploidSelect (freq p) ![![w i, 1], ![1, v i]] 0
    let haploid (a : ι → ℝ) (p : ℝ) :=
      ∑ i, c i * Selection.select (freq p) ![a i, 1] 0
    (∀ w v : ι → ℝ, (∀ i, 0 < w i) → (∀ i, 0 < v i) →
      let F := diploid w v
      let d₀ := ∑ i, c i / v i
      let d₁ := ∑ i, c i / w i
      F 0 = 0 ∧ F 1 = 1 ∧ HasDerivAt F d₀ 0 ∧ HasDerivAt F d₁ 1 ∧
        (1 < d₀ → ∀ᶠ p in 𝓝[>] 0, p < F p) ∧
        (1 < d₁ → ∀ᶠ p in 𝓝[<] 1, F p < p) ∧
        (1 < d₀ → 1 < d₁ → ∃ p ∈ Ioo 0 1, F p = p) ∧
        (d₀ < 1 → ∀ᶠ p in 𝓝[Icc 0 1] 0, Tendsto (fun n : ℕ ↦ F^[n] p) atTop (𝓝 0)) ∧
        (d₁ < 1 → ∀ᶠ p in 𝓝[Icc 0 1] 1, Tendsto (fun n : ℕ ↦ F^[n] p) atTop (𝓝 1))) ∧
    (∀ a : ι → ℝ, (∀ i, 0 < a i) →
      let H := haploid a
      let m₁ := ∑ i, c i * a i
      let m₂ := ∑ i, c i * (a i) ^ 2
      let r := ∑ i, c i / a i
      EqOn H (diploid a (fun i ↦ (a i)⁻¹)) (Icc 0 1) ∧
        (∀ p ∈ Icc 0 1, haploid (fun i ↦ (a i)⁻¹) (1 - p) = 1 - H p) ∧
        HasDerivAt H m₁ 0 ∧ HasDerivAt H r 1 ∧
        ((∀ᶠ p in 𝓝[>] 0, p < H p) ↔ 1 < m₁) ∧
        ((∀ᶠ p in 𝓝[<] 1, H p < p) ↔ 1 < r) ∧
        ((fun p ↦ H p - (p * m₁ - p ^ 2 * ∑ i, c i * a i * (a i - 1))) =O[𝓝 0]
          (fun p : ℝ ↦ p ^ 3)) ∧
        m₁ ^ 2 ≤ m₂ ∧
        ((∀ i, a i = 1) → EqOn H id (Icc 0 1)) ∧
        (m₁ = 1 →
          ((fun p ↦ H p - p + p ^ 2 * (m₂ - 1)) =O[𝓝 0] (fun p : ℝ ↦ p ^ 3)) ∧
          (m₂ = 1 ↔ ∀ i, a i = 1) ∧
          ((∃ i, a i ≠ 1) → ∀ᶠ p in 𝓝[>] 0, H p < p)))

end MathlibExt.Biology.PopulationGenetics.Levene
