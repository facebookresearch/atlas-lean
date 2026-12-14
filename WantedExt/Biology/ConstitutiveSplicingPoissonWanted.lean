/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Poisson law of the constitutive splicing master equation

Transcription of unspliced RNA `U` at a deterministic rate `α(t)`, splicing to `S` at rate `β` and
degradation of `S` at rate `γ`, `∅ → U → S → ∅`: the chemical master equation of the copy numbers
and its product Poisson solution.
-/

@[expose] public section

namespace WantedExt.Biology.ConstitutiveSplicingPoissonWanted

open MeasureTheory ProbabilityTheory Filter Topology

/-- **Flow of the constitutive splicing master equation.** For a transcription rate `a`, a splicing
rate `β`, a degradation rate `γ` and a function `p` on the copy-number states `x = (x_u, x_s)`,
the net probability flow into `x` of the reactions `∅ → U` (rate `a`), `U → S` (rate `β x_u`) and
`S → ∅` (rate `γ x_s`):
`a (p(x_u - 1, x_s) - p(x)) + β ((x_u + 1) p(x_u + 1, x_s - 1) - x_u p(x))
+ γ ((x_s + 1) p(x_u, x_s + 1) - x_s p(x))`, where a term whose state has a negative coordinate
is `0`.

Source: G. Gorin, M. Fang, T. Chari and L. Pachter, "RNA velocity unraveled", PLoS Computational
Biology 18 (2022), e1010492, Eq. (17) for the reactions and Eq. (9) for the form of the master
equation of a birth–death process, https://doi.org/10.1371/journal.pcbi.1010492. -/
noncomputable def splicingFlow (a β γ : ℝ) (p : ℕ × ℕ → ℝ) (x : ℕ × ℕ) : ℝ :=
  a * ((if x.1 = 0 then 0 else p (x.1 - 1, x.2)) - p x) +
    β * ((x.1 + 1 : ℝ) * (if x.2 = 0 then 0 else p (x.1 + 1, x.2 - 1)) - (x.1 : ℝ) * p x) +
    γ * ((x.2 + 1 : ℝ) * p (x.1, x.2 + 1) - (x.2 : ℝ) * p x)

/-- **Product of two Poisson masses.** The mass at `x = (x_u, x_s)` of the law of two independent
Poisson variables with means `m_u` and `m_s`,
`e^{-m_u} m_u^{x_u} / x_u! · e^{-m_s} m_s^{x_s} / x_s!`, via Mathlib's
`ProbabilityTheory.poissonMeasure`. `Real.toNNReal` sends a negative mean to `0`, whose Poisson law
is the point mass at `0`.

Source: G. Gorin, M. Fang, T. Chari and L. Pachter, "RNA velocity unraveled", PLoS Computational
Biology 18 (2022), e1010492, Eq. (18), https://doi.org/10.1371/journal.pcbi.1010492. -/
noncomputable def productPoisson (mU mS : ℝ) (x : ℕ × ℕ) : ℝ :=
  (poissonMeasure (Real.toNNReal mU)).real {x.1} * (poissonMeasure (Real.toNNReal mS)).real {x.2}

/-- **Characteristic of one unspliced molecule.** For splicing rate `β` and degradation rate `γ`
with `β ≠ γ`, shifted generating-function arguments `u_u`, `u_s` and age `s`:
`U₁(u_u, u_s; s) = u_s β/(β - γ) e^{-γ s} + (u_u - u_s β/(β - γ)) e^{-β s}`. With `β = γ` the
quotient is `0` by the convention `x / 0 = 0`, and the expression is not the characteristic.

Source: G. Gorin, M. Fang, T. Chari and L. Pachter, "RNA velocity unraveled", PLoS Computational
Biology 18 (2022), e1010492, Eq. (18), https://doi.org/10.1371/journal.pcbi.1010492. -/
noncomputable def unsplicedCharacteristic (β γ uU uS s : ℝ) : ℝ :=
  uS * (β / (β - γ)) * Real.exp (-γ * s) + (uU - uS * (β / (β - γ))) * Real.exp (-β * s)

/-- **Mean unspliced count.** For a transcription rate `α`, splicing rate `β`, initial mean `m_u`
and time `t`: `μ_u(t) = m_u e^{-β t} + ∫₀ᵗ α(t - s) e^{-β s} ds`.

Source: G. Gorin, M. Fang, T. Chari and L. Pachter, "RNA velocity unraveled", PLoS Computational
Biology 18 (2022), e1010492, Eqs. (1) and (18); the source writes the integral, which starts from
zero molecules, and does not write the term `m_u e^{-β t}`,
https://doi.org/10.1371/journal.pcbi.1010492. -/
noncomputable def meanUnspliced (α : ℝ → ℝ) (β mU t : ℝ) : ℝ :=
  mU * Real.exp (-β * t) + ∫ s in (0 : ℝ)..t, α (t - s) * Real.exp (-β * s)

/-- **Mean spliced count.** For a transcription rate `α`, splicing rate `β`, degradation rate `γ`
with `β ≠ γ`, initial means `m_u`, `m_s` and time `t`:
`μ_s(t) = m_s e^{-γ t} + m_u β/(β - γ) (e^{-γ t} - e^{-β t})
+ ∫₀ᵗ α(t - s) β/(β - γ) (e^{-γ s} - e^{-β s}) ds`.

Source: G. Gorin, M. Fang, T. Chari and L. Pachter, "RNA velocity unraveled", PLoS Computational
Biology 18 (2022), e1010492, Eqs. (1) and (18); the source writes the integral, which starts from
zero molecules, and does not write the two terms in `m_s` and `m_u`,
https://doi.org/10.1371/journal.pcbi.1010492. -/
noncomputable def meanSpliced (α : ℝ → ℝ) (β γ mU mS t : ℝ) : ℝ :=
  mS * Real.exp (-γ * t) + mU * (β / (β - γ)) * (Real.exp (-γ * t) - Real.exp (-β * t)) +
    ∫ s in (0 : ℝ)..t, α (t - s) * (β / (β - γ)) * (Real.exp (-γ * s) - Real.exp (-β * s))

/-- **Occupation measure over a uniform sampling window.** For a horizon `T`, the mass at
`x = (x_u, x_s)` of the time average over `[0, T]` of the product Poisson laws with means
`μ_u(t)` and `μ_s(t)`: `P(x) = T⁻¹ ∫₀ᵀ P(x; t) dt`, a mixture of product Poisson laws.

Source: G. Gorin, M. Fang, T. Chari and L. Pachter, "RNA velocity unraveled", PLoS Computational
Biology 18 (2022), e1010492, Eq. (18), https://doi.org/10.1371/journal.pcbi.1010492. -/
noncomputable def occupationPMF (α : ℝ → ℝ) (β γ mU mS T : ℝ) (x : ℕ × ℕ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T,
    productPoisson (meanUnspliced α β mU t) (meanSpliced α β γ mU mS t) x

/-- **Poisson law of the constitutive splicing master equation, as a statement.** Let the
transcription rate `α` be nonnegative and integrable on every interval `[0, t]` with `t ≥ 0`,
let `β > 0` and `γ > 0` be the splicing and degradation rates with `β ≠ γ`, and let the initial
law be the product of Poisson laws with means `m_u ≥ 0` and `m_s ≥ 0` (zero molecules when both
vanish). Write `P(x; t)` for the product Poisson mass with means `μ_u(t)` and `μ_s(t)` of
`meanUnspliced` and `meanSpliced`, and `U₁` for `unsplicedCharacteristic`. Then:
1. for every `t ≥ 0` and real `u_u`, `u_s`, the shifted generating function
   `Σ_x P(x; t) (u_u + 1)^{x_u} (u_s + 1)^{x_s}` converges to
   `exp(m_u U₁(u_u, u_s; t) + m_s u_s e^{-γ t} + ∫₀ᵗ α(t - s) U₁(u_u, u_s; s) ds)`, and the
   exponent equals `μ_u(t) u_u + μ_s(t) u_s`;
2. `P` solves the master equation from the initial law in integrated form: for every `t ≥ 0` and
   state `x`, `P(x; t) = P(x; 0) + ∫₀ᵗ F_{α(s)}(P(·; s))(x) ds`, where `F_a = splicingFlow a β γ`;
3. it is the only solution in integrated form, from the same initial law, that is nonnegative, has
   total mass `1` at every time `t ≥ 0` and has an integrable flow;
4. the means solve `μ_u' = α - β μ_u` and `μ_s' = β μ_u - γ μ_s` in integrated form, from
   `μ_u(0) = m_u` and `μ_s(0) = m_s`;
5. for every constant rate `a ≥ 0`, the product of the Poisson laws with means `a / β` and
   `a / γ` is stationary: the flow vanishes at every state;
6. if `α` equals a constant `a ≥ 0` on `[0, ∞)`, then `P(x; t)` converges, as `t → ∞`, to that
   stationary mass at every state.

In particular `U` and `S` are independent Poisson variables at every time, and the occupation
measure `occupationPMF` over `[0, T]` is a mixture of product Poisson laws.

The source states the product Poisson law and the generating function starting from zero molecules
(it writes no initial term, while saying that its derivation presupposes a start at steady state and
leaving initial conditions to a reference), and the mean equations. The source does not prove the
form with a product Poisson initial law, the integrated form of the master equation, the uniqueness
class of item 3, the stationary law of item 5, or the convergence of item 6. The source takes `α`
piecewise constant in its model and says that a deterministic `α` is handled by quadrature; the
statement takes any nonnegative locally integrable `α`, and the source does not prove it in that
generality.

Source: G. Gorin, M. Fang, T. Chari and L. Pachter, "RNA velocity unraveled", PLoS Computational
Biology 18 (2022), e1010492, Eq. (1), "The canonical velocity model", Eqs. (17)–(18), and
"PGF-tractable models", https://doi.org/10.1371/journal.pcbi.1010492. -/
public theorem_wanted constitutive_splicing_poisson_law
    (α : ℝ → ℝ) (β γ mU mS : ℝ)
    (hα : ∀ t, 0 ≤ t → 0 ≤ α t) (hαi : ∀ t, 0 ≤ t → IntervalIntegrable α volume 0 t)
    (hβ : 0 < β) (hγ : 0 < γ) (hβγ : β ≠ γ) (hmU : 0 ≤ mU) (hmS : 0 ≤ mS) :
    (∀ t : ℝ, 0 ≤ t → ∀ uU uS : ℝ,
      HasSum (fun x : ℕ × ℕ =>
          productPoisson (meanUnspliced α β mU t) (meanSpliced α β γ mU mS t) x *
            (uU + 1) ^ x.1 * (uS + 1) ^ x.2)
        (Real.exp (mU * unsplicedCharacteristic β γ uU uS t + mS * uS * Real.exp (-γ * t) +
          ∫ s in (0 : ℝ)..t, α (t - s) * unsplicedCharacteristic β γ uU uS s)) ∧
      mU * unsplicedCharacteristic β γ uU uS t + mS * uS * Real.exp (-γ * t) +
          (∫ s in (0 : ℝ)..t, α (t - s) * unsplicedCharacteristic β γ uU uS s) =
        meanUnspliced α β mU t * uU + meanSpliced α β γ mU mS t * uS) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x : ℕ × ℕ,
      productPoisson (meanUnspliced α β mU t) (meanSpliced α β γ mU mS t) x =
        productPoisson mU mS x +
          ∫ s in (0 : ℝ)..t, splicingFlow (α s) β γ
            (productPoisson (meanUnspliced α β mU s) (meanSpliced α β γ mU mS s)) x) ∧
    (∀ p : ℝ → ℕ × ℕ → ℝ,
      (∀ x, p 0 x = productPoisson mU mS x) →
      (∀ t, 0 ≤ t → ∀ x, 0 ≤ p t x) →
      (∀ t, 0 ≤ t → HasSum (p t) 1) →
      (∀ t, 0 ≤ t → ∀ x,
        IntervalIntegrable (fun s => splicingFlow (α s) β γ (p s) x) volume 0 t) →
      (∀ t, 0 ≤ t → ∀ x,
        p t x = p 0 x + ∫ s in (0 : ℝ)..t, splicingFlow (α s) β γ (p s) x) →
      ∀ t, 0 ≤ t → ∀ x,
        p t x = productPoisson (meanUnspliced α β mU t) (meanSpliced α β γ mU mS t) x) ∧
    (∀ t : ℝ, 0 ≤ t →
      meanUnspliced α β mU t =
          mU + ∫ s in (0 : ℝ)..t, (α s - β * meanUnspliced α β mU s) ∧
        meanSpliced α β γ mU mS t =
          mS + ∫ s in (0 : ℝ)..t,
            (β * meanUnspliced α β mU s - γ * meanSpliced α β γ mU mS s)) ∧
    (∀ a : ℝ, 0 ≤ a → ∀ x : ℕ × ℕ,
      splicingFlow a β γ (productPoisson (a / β) (a / γ)) x = 0) ∧
    (∀ a : ℝ, 0 ≤ a → (∀ t, 0 ≤ t → α t = a) → ∀ x : ℕ × ℕ,
      Tendsto (fun t => productPoisson (meanUnspliced α β mU t) (meanSpliced α β γ mU mS t) x)
        atTop (𝓝 (productPoisson (a / β) (a / γ) x)))

end WantedExt.Biology.ConstitutiveSplicingPoissonWanted
