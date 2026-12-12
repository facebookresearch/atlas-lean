/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Demography.LayeredAgePopulation.Branching

/-! # Leading-layer age profiles, convergence, and branching moments -/

open Filter Finset MeasureTheory ProbabilityTheory Polynomial Set
open scoped Topology ENNReal NNReal

@[expose] public section

namespace Domains.Biology.Demography.LayeredAgePopulation

variable {n : ℕ} (M : Parameters n)

/-- The intrinsic rate has the sign of the excess resident daughter mean over one; in
particular the absorbing layer has a positive rate. Existence of the integrable root is
Hypothesis/Definition 4, not a consequence assumed from the bounds alone.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Remark 5](https://arxiv.org/abs/1712.05372v1). -/
theorem_wanted intrinsic_rate_sign (hM : Admissible M) (j : Fin (n + 1)) (r : ℝ)
    (hr : IsIntrinsicRate M j r) :
    (r < 0 ↔ stay M j < 1 / 2) ∧ (r = 0 ↔ stay M j = 1 / 2) ∧
      (0 < r ↔ 1 / 2 < stay M j)

/-- At the unique greatest intrinsic rate the population has a unique normalized right
age profile and adjoint. The right profile vanishes strictly upstream of the leading layer,
and the adjoint vanishes strictly downstream. Uniqueness of the adjoint concerns ages `a ≥ 0`.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Theorem 11, (P), (D), and the defining recurrences (11) and (13)](https://arxiv.org/abs/1712.05372v1).

The support assertions follow (11) and (13), not the sentence after (16) that calls the
adjoint's zero layers upstream. Solving (13) uses `2 p_L^(k) dB_k*(λc)` in the numerator
and `1 − 2 p_S^(k) dB_k*(λc)` in the denominator for each `k = j,…,c−1`; (14) prints
the numerator at `k−1` instead. -/
theorem_wanted leading_eigenTriple (hM : Admissible M) (growth : Fin (n + 1) → ℝ) (c : Fin (n + 1))
    (hgrowth : ∀ j, IsIntrinsicRate M j (growth j)) (hc : IsLeading growth c)
    (htail : TailRegular M growth) :
    ∃ v φ, IsEigenTriple M (growth c) v φ ∧
      (∀ j < c, v j = 0) ∧ (∀ j > c, ∀ a ≥ 0, φ j a = 0) ∧
      ∀ v' φ', IsEigenTriple M (growth c) v' φ' →
        v' = v ∧ ∀ j a, 0 ≤ a → φ' j a = φ j a

/-- The global weighted `L¹` error decays exponentially up to a polynomial of degree at
most `J−1`, where `J = n+1`. The reference profile is scaled by its adjoint pairing with the
initial population; the weights solve the isolated-layer adjoint equations.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, global conclusion of Theorem 12](https://arxiv.org/abs/1712.05372v1).

The common positive decay rate is the supported global form. The preceding printed
layer-specific exponential factor can miss a slower rate carried by upstream forcing (§3.2). -/
theorem_wanted weighted_age_convergence (hM : Admissible M)
    (growth : Fin (n + 1) → ℝ) (c : Fin (n + 1)) (hgrowth : ∀ j, IsIntrinsicRate M j (growth j))
    (hc : IsLeading growth c) (htail : TailRegular M growth) (v : Fin (n + 1) → ℝ)
    (φ : Fin (n + 1) → ℝ → ℝ) (heig : IsEigenTriple M (growth c) v φ) :
    ∃ ψ : Fin (n + 1) → ℝ → ℝ, (∀ j, IsIsolatedWeight M j (growth j) (ψ j)) ∧
      ∃ β : ℝ[X], β.natDegree ≤ n ∧ ∃ μ : ℝ, 0 < μ ∧
        ∀ initial ρ, IsSolution M initial ρ → ∀ t ≥ 0,
          let η := agePair initial φ
          (∑ j, layerError M (growth c) v η ρ ψ j t) ≤
            β.eval t * Real.exp (-μ * t) *
              ∑ j, ∫ a in Ioi 0, |initial j a - η * modeProfile M (growth c) v j a| * ψ j a

/-- For the stochastic population, the discounted adjoint pairing is a martingale, is square
integrable at each finite time, and has an almost-sure limit. The adjoint is supplied as a
bounded nonnegative solution of (D).

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Theorem 13 and proof, (36)–(37)](https://arxiv.org/abs/1712.05372v1).

This does not assert unconditional nondegeneracy: with initial cells strictly downstream of
the leading layer, the pairing is identically zero. It also does not infer global `L²`
convergence from the source's printed finite-horizon quadratic-variation estimate. -/
theorem_wanted discounted_population_martingale (hM : Admissible M)
    (growth : Fin (n + 1) → ℝ) (c : Fin (n + 1)) (hgrowth : ∀ j, IsIntrinsicRate M j (growth j))
    (hc : IsLeading growth c) (φ : Fin (n + 1) → ℝ → ℝ) (hφ : IsAdjoint M (growth c) φ)
    {m : ℕ} (hm : 0 < m) (initial : Fin m → Cell n) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Q : Draws M initial μ) (hQ : Nonexplosive Q)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (hF : IsHistory Q F) :
    Martingale (martingaleWeight Q (growth c) φ) F μ ∧
      (∀ t, MemLp (martingaleWeight Q (growth c) φ t) 2 μ) ∧
      ∃ limit : Ω → ℝ, ∀ᵐ ω ∂μ,
        Tendsto (fun t => martingaleWeight Q (growth c) φ t ω) atTop (𝓝 (limit ω))

/-- Starting from one newborn in the first layer, the rescaled mean number of cells of age
at most `a` converges to the explicit leading-mode constant; it is zero strictly upstream.
The rates are all distinct in this renewal theorem.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Theorem 14 and proof, (45)–(49)](https://arxiv.org/abs/1712.05372v1).

The leading-layer case includes the upstream product from (46), which the display in the
statement omits when `c` is not the first layer. -/
theorem_wanted first_cell_mean_limit (hM : Admissible M)
    (growth : Fin (n + 1) → ℝ) (c : Fin (n + 1)) (hgrowth : ∀ j, IsIntrinsicRate M j (growth j))
    (hc : IsLeading growth c) (hdistinct : Function.Injective growth) (htail : TailRegular M growth)
    (v : Fin (n + 1) → ℝ) (φ : Fin (n + 1) → ℝ → ℝ) (heig : IsEigenTriple M (growth c) v φ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Q : Draws M (fun _ : Fin 1 => ((0 : Fin (n + 1)), (0 : ℝ≥0))) μ) (hQ : Nonexplosive Q)
    (j : Fin (n + 1)) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun t => Real.exp (-growth c * t) * meanCount Q j a t) atTop
      (𝓝 (if j < c then 0 else firstCellFactor M (growth c) v c *
        ∫ s in 0..a, modeProfile M (growth c) v j s))

end Domains.Biology.Demography.LayeredAgePopulation
