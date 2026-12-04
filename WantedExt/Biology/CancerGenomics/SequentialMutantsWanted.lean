/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.SequentialMutants

/-!
# Almost sure and small-mutation limits of sequential mutant populations

Statements for the sequential-mutation model of Nicholson, Cheek and Antal built in
`Domains.Biology.CancerGenomics.SequentialMutants`, whose proofs need the martingale and
branching-process limit theory of the source and are not given here.

* `exists_ae_tendsto_cellCount` (Proposition 1, Lemma 2, Corollary 1): for rates with
  `β_1 < α_1` and `ν_i > 0`, conditioned on the survival of the type-`1` population, each
  `Z_n(t) / (t^{r_n - 1} e^{δ_n t})` converges almost surely to a positive `V_n`, `V_1` is
  exponential of mean `α_1 / λ_1`, and `V_{n+1}` is `ν_n V_n / (δ_n - λ_{n+1})` or
  `ν_n V_n / r_n` when `λ_{n+1} < δ_n` or `λ_{n+1} = δ_n`.
* `ae_tendsto_seededClones` (Lemma 1): the large-time limits of clones seeded at the points of a
  Poisson process whose intensity `f` satisfies `f(t) / (t^r e^{δ t}) → x`.
* `ae_tendsto_approxCount` (Proposition 2), `integral_exp_neg_approxAmplitude_succ`
  (Corollary 2) and `hasOrderedSmallLimit_approxAmplitude` (Proposition 3): the approximate
  model has positive almost sure amplitudes `V*_n`, their Laplace transforms satisfy
  `E e^{-θ V*_{n+1}} = E e^{-h_n(θ) V*_n}`, and in the ordered limit `ν_1 → 0, …, ν_n → 0` the
  Laplace transform of `F_n(ν) V*_{n+1}` tends to
  `(1 + (α_1/λ_1) θ^{δ_1/δ_{n+1}} ∏_{i=1}^n κ_i^{δ_1/δ_i})⁻¹`. By
  `Domains.Biology.CancerGenomics.SequentialMutants.mittagLefflerLaplace_cumulativeScale_mul_scale`
  this is the Mittag-Leffler Laplace transform with tail parameter `δ_1 / δ_{n+1}` and scale
  `F_n(ν) ω_{n+1}` (Theorem 1).
* `mittagLeffler_limits` (Proposition 1, Lemma 2, Corollary 1 and Proposition 3 as one
  statement): the conclusions of `exists_ae_tendsto_cellCount`, with the rescaled population
  written `t^{-(r_n - 1)} e^{-δ_n t} Z_n(t)` and the linked amplitudes written
  `V_{n+1} = ν_n / (δ_n - λ_{n+1}) · V_n` (if `λ_{n+1} < δ_n`) and `V_{n+1} = ν_n / r_n · V_n`
  (if `λ_{n+1} = δ_n`); and, for each `n`, the tail index `a = λ_1 / δ_{n+1}` with
  `0 < a ≤ 1`, the ordered limit of `hasOrderedSmallLimit_approxAmplitude` with its exponents
  written with `λ_1`, and that limit as the Mittag-Leffler Laplace transform `(1 + (ω θ)^a)⁻¹`
  with the scale `ω = (α_1/λ_1)^{δ_{n+1}/λ_1} ∏_{i=1}^n κ_i^{δ_{n+1}/δ_i} > 0` (the scale
  displayed before Eq. (17)). Its body derives the statement from `exists_ae_tendsto_cellCount`
  and `hasOrderedSmallLimit_approxAmplitude`, referenced with `❰…❱`.

## References

* M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
  populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Results, Eqs. (1)–(3);
  Methods, Propositions 1–3, Lemmas 1 and 2, Corollaries 1 and 2, Theorem 1 and the scale
  parameter displayed before Eq. (17).
  <https://doi.org/10.1371/journal.pcbi.1011289>, PMCID PMC10359018.
* M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
  populations", preprint arXiv:2208.02088v3 (2023), Proposition 5.1, Lemma 5.3, Corollary 5.4
  and Proposition 5.7. <https://arxiv.org/abs/2208.02088v3>
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.SequentialMutantsWanted

open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open Domains.Biology.CancerGenomics.SequentialMutants

open scoped NNReal

/-- **Almost sure limits of sequential mutant populations.** For rates with `β_1 < α_1`, a number
`N` of tracked types and `ν_i > 0` for `1 ≤ i < N`, under the law `exactMeasure p N` conditioned
on `survivalSet p N` there are real random variables `V n` such that: for `1 ≤ n ≤ N`, almost
surely `0 < V n` and `Z_n(t) / (t^{r_n - 1} e^{δ_n t}) → V n` as `t → ∞`, with
`Z_n(t) = cellCount p N n ω t`; if `N ≥ 1`, then `V 1` is exponential of rate `λ_1 / α_1` (mean
`α_1 / λ_1`); and for `1 ≤ n < N`, almost surely `V (n + 1) = ν_n V n / (δ_n - λ_{n+1})` if
`λ_{n+1} < δ_n`, and `V (n + 1) = ν_n V n / r_n` if `λ_{n+1} = δ_n`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Proposition 1,
Lemma 2 and Corollary 1; Results, Eqs. (1) and (3). -/
public theorem_wanted exists_ae_tendsto_cellCount (p : Rates) (h1 : p.β 1 < p.α 1) (N : ℕ)
    (hν : ∀ i, 1 ≤ i → i < N → 0 < p.ν i) :
    ∃ V : ℕ → Steps N → ℝ,
      (∀ n, 1 ≤ n → n ≤ N → ∀ᵐ ω ∂(exactMeasure p N)[|survivalSet p N],
        0 < V n ω ∧ Tendsto (fun t : ℝ => (cellCount p N n ω t : ℝ) /
          (t ^ (maxCount p n - 1) * exp (runMax p n * t))) atTop (𝓝 (V n ω))) ∧
      (1 ≤ N → HasLaw (V 1) (expMeasure (netRate p 1 / p.α 1))
        ((exactMeasure p N)[|survivalSet p N])) ∧
      (∀ n, 1 ≤ n → n < N → netRate p (n + 1) < runMax p n →
        ∀ᵐ ω ∂(exactMeasure p N)[|survivalSet p N],
          V (n + 1) ω = p.ν n * V n ω / (runMax p n - netRate p (n + 1))) ∧
      (∀ n, 1 ≤ n → n < N → netRate p (n + 1) = runMax p n →
        ∀ᵐ ω ∂(exactMeasure p N)[|survivalSet p N],
          V (n + 1) ω = p.ν n * V n ω / maxCount p n)

/-- **Large-time number of mutants seeded by a deterministic source.** Let `f` be nonnegative on
`[0, ∞)`, right-continuous at every `t ≥ 0` with a left limit at every `t > 0`, and let
`x > 0`, `δ > 0`, `r ≥ 0` with `f(t) / (t^r e^{δ t}) → x` as `t → ∞`. For clone rates `b`, `d`
with `λ = b - d`, almost surely under `seedInputMeasure b d` the population
`Z(t) = seededClones f b d ω t` satisfies `Z(t) / (t^r e^{δ t}) → x / (δ - λ)` if `λ < δ`, and
`Z(t) / (t^{r+1} e^{δ t}) → x / (r + 1)` if `λ = δ`; if `δ < λ`, there is an integrable random
variable `V` with mean `∫_0^∞ e^{-λ s} f(s) ds` such that almost surely `0 < V` and
`e^{-λ t} Z(t) → V`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Lemma 1. -/
public theorem_wanted ae_tendsto_seededClones (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hfr : ∀ t, 0 ≤ t → ContinuousWithinAt f (Set.Ici t) t)
    (hfl : ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) {x δ r : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hr : 0 ≤ r) (hlim : Tendsto (fun t => f t / (t ^ r * exp (δ * t))) atTop (𝓝 x))
    (b d : ℝ≥0) :
    ((b : ℝ) - d < δ → ∀ᵐ ω ∂seedInputMeasure b d,
        Tendsto (fun t => seededClones f b d ω t / (t ^ r * exp (δ * t))) atTop
          (𝓝 (x / (δ - ((b : ℝ) - d))))) ∧
      ((b : ℝ) - d = δ → ∀ᵐ ω ∂seedInputMeasure b d,
        Tendsto (fun t => seededClones f b d ω t / (t ^ (r + 1) * exp (δ * t))) atTop
          (𝓝 (x / (r + 1)))) ∧
      (δ < (b : ℝ) - d → ∃ V : SeedInput → ℝ,
        (∀ᵐ ω ∂seedInputMeasure b d, 0 < V ω ∧
          Tendsto (fun t => seededClones f b d ω t / exp (((b : ℝ) - d) * t)) atTop
            (𝓝 (V ω))) ∧
        Integrable V (seedInputMeasure b d) ∧
        ∫ ω, V ω ∂seedInputMeasure b d = ∫ s in Set.Ioi 0, exp (-(((b : ℝ) - d) * s)) * f s)

/-- **Almost sure limits in the approximate model.** For rates with `β_1 < α_1`, `n ≥ 1` and
`ν_i > 0` for `1 ≤ i < n`, almost surely under `approxMeasure p`, `0 < V*_n` and
`Z*_n(t) / (t^{r_n - 1} e^{δ_n t}) → V*_n` as `t → ∞`, with `Z*_n = approxCount p n` and
`V*_n = approxAmplitude p n`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Proposition 2. -/
public theorem_wanted ae_tendsto_approxCount (p : Rates) (h1 : p.β 1 < p.α 1) (n : ℕ)
    (hn : 1 ≤ n) (hν : ∀ i, 1 ≤ i → i < n → 0 < p.ν i) :
    ∀ᵐ ω ∂approxMeasure p, 0 < approxAmplitude p n ω ∧
      Tendsto (fun t : ℝ => approxCount p n ω t / (t ^ (maxCount p n - 1) *
        exp (runMax p n * t))) atTop (𝓝 (approxAmplitude p n ω))

/-- **Laplace recursion of the approximate amplitudes.** For rates with `β_1 < α_1`, `n ≥ 1`,
`ν_i > 0` for `1 ≤ i ≤ n` and `θ ≥ 0`, `E e^{-θ V*_{n+1}} = E e^{-h_n(θ) V*_n}` under
`approxMeasure p`, with `h_n = laplaceStep p n`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Corollary 2. -/
public theorem_wanted integral_exp_neg_approxAmplitude_succ (p : Rates) (h1 : p.β 1 < p.α 1)
    (n : ℕ) (hn : 1 ≤ n) (hν : ∀ i, 1 ≤ i → i ≤ n → 0 < p.ν i) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ ω, exp (-(θ * approxAmplitude p (n + 1) ω)) ∂approxMeasure p =
      ∫ ω, exp (-(laplaceStep p n θ * approxAmplitude p n ω)) ∂approxMeasure p

/-- **Small-mutation Mittag-Leffler limit of the approximate amplitudes.** For rates with
`β_1 < α_1`, `n : ℕ` and `θ ≥ 0`, with the mutation rates of `p` replaced by `ν`, the Laplace
transform `E e^{-θ F_n(ν) V*_{n+1}}` under `approxMeasure p` has the ordered limit
`(1 + (α_1/λ_1) θ^{δ_1/δ_{n+1}} ∏_{i=1}^n κ_i^{δ_1/δ_i})⁻¹` as `ν_1 → 0, …, ν_n → 0`
(`HasOrderedSmallLimit`).

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Proposition 3 and
Theorem 1. -/
public theorem_wanted hasOrderedSmallLimit_approxAmplitude (p : Rates) (h1 : p.β 1 < p.α 1)
    (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    HasOrderedSmallLimit (fun ν => ∫ ω, exp (-(θ * cumulativeScale { p with ν := ν } n *
        approxAmplitude { p with ν := ν } (n + 1) ω)) ∂approxMeasure p) n
      (1 + (p.α 1 : ℝ) / netRate p 1 * θ ^ (runMax p 1 / runMax p (n + 1)) *
        ∏ i ∈ Icc 1 n, kappa p i ^ (runMax p 1 / runMax p i))⁻¹

/-- **Mittag-Leffler limits for sequential mutations in exponentially growing populations.** Let
`p` be rates with `β_1 < α_1`, with `λ_n = α_n - β_n` (`netRate`), `δ_n` (`runMax`) and `r_n`
(`maxCount`), and let `N` be a number of tracked types with `ν_i > 0` for `1 ≤ i < N`. Then:

* under the law `exactMeasure p N` conditioned on `survivalSet p N`, there are real random
  variables `V n` such that, for `1 ≤ n ≤ N`, almost surely `0 < V n` and
  `t^{-(r_n - 1)} e^{-δ_n t} Z_n(t) → V n` as `t → ∞`, with `Z_n(t) = cellCount p N n ω t`; if
  `N ≥ 1`, then `V 1` is exponential of rate `λ_1 / α_1`; and for `1 ≤ n < N`, almost surely
  `V (n + 1) = ν_n / (δ_n - λ_{n+1}) · V n` if `λ_{n+1} < δ_n`, and
  `V (n + 1) = ν_n / r_n · V n` if `λ_{n+1} = δ_n`;
* for every `n : ℕ`, the tail index `a = λ_1 / δ_{n+1}` satisfies `0 < a ≤ 1`; for every
  `θ ≥ 0`, with the mutation rates of `p` replaced by `ν`, the Laplace transform
  `E e^{-θ F_n(ν) V*_{n+1}}` under `approxMeasure p` has the ordered limit
  `(1 + (α_1/λ_1) θ^a ∏_{i=1}^n κ_i^{λ_1/δ_i})⁻¹` as `ν_1 → 0, …, ν_n → 0`
  (`HasOrderedSmallLimit`); and for every `θ ≥ 0` this limit is the Mittag-Leffler Laplace
  transform `(1 + (ω θ)^a)⁻¹` (`mittagLefflerLaplace`) with tail parameter `a` and the scale
  `ω = (α_1/λ_1)^{δ_{n+1}/λ_1} ∏_{i=1}^n κ_i^{δ_{n+1}/δ_i}`, which is positive.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Proposition 1,
Lemma 2, Corollary 1 and Proposition 3, and the scale parameter displayed before Eq. (17)
(arXiv:2208.02088v3: Proposition 5.1, Lemma 5.3, Corollary 5.4, Proposition 5.7 and the display
before Eq. (17)). -/
public theorem_wanted mittagLeffler_limits (p : Rates) (h1 : p.β 1 < p.α 1) (N : ℕ)
    (hν : ∀ i, 1 ≤ i → i < N → 0 < p.ν i) :
    (∃ V : ℕ → Steps N → ℝ,
      (∀ n, 1 ≤ n → n ≤ N → ∀ᵐ ω ∂(exactMeasure p N)[|survivalSet p N],
        0 < V n ω ∧ Tendsto (fun t : ℝ => (t ^ (maxCount p n - 1))⁻¹ *
          exp (-(runMax p n * t)) * (cellCount p N n ω t : ℝ)) atTop (𝓝 (V n ω))) ∧
      (1 ≤ N → HasLaw (V 1) (expMeasure (netRate p 1 / p.α 1))
        ((exactMeasure p N)[|survivalSet p N])) ∧
      (∀ n, 1 ≤ n → n < N → netRate p (n + 1) < runMax p n →
        ∀ᵐ ω ∂(exactMeasure p N)[|survivalSet p N],
          V (n + 1) ω = (p.ν n : ℝ) / (runMax p n - netRate p (n + 1)) * V n ω) ∧
      (∀ n, 1 ≤ n → n < N → netRate p (n + 1) = runMax p n →
        ∀ᵐ ω ∂(exactMeasure p N)[|survivalSet p N],
          V (n + 1) ω = (p.ν n : ℝ) / maxCount p n * V n ω)) ∧
    ∀ n : ℕ,
      (0 < netRate p 1 / runMax p (n + 1) ∧ netRate p 1 / runMax p (n + 1) ≤ 1) ∧
      (∀ θ : ℝ, 0 ≤ θ →
        HasOrderedSmallLimit (fun ν => ∫ ω, exp (-(θ * cumulativeScale { p with ν := ν } n *
            approxAmplitude { p with ν := ν } (n + 1) ω)) ∂approxMeasure p) n
          (1 + (p.α 1 : ℝ) / netRate p 1 * θ ^ (netRate p 1 / runMax p (n + 1)) *
            ∏ i ∈ Icc 1 n, kappa p i ^ (netRate p 1 / runMax p i))⁻¹) ∧
      0 < ((p.α 1 : ℝ) / netRate p 1) ^ (runMax p (n + 1) / netRate p 1) *
        ∏ i ∈ Icc 1 n, kappa p i ^ (runMax p (n + 1) / runMax p i) ∧
      ∀ θ : ℝ, 0 ≤ θ →
        (1 + (p.α 1 : ℝ) / netRate p 1 * θ ^ (netRate p 1 / runMax p (n + 1)) *
            ∏ i ∈ Icc 1 n, kappa p i ^ (netRate p 1 / runMax p i))⁻¹ =
          mittagLefflerLaplace (netRate p 1 / runMax p (n + 1))
            (((p.α 1 : ℝ) / netRate p 1) ^ (runMax p (n + 1) / netRate p 1) *
              ∏ i ∈ Icc 1 n, kappa p i ^ (runMax p (n + 1) / runMax p i)) θ := by
  have hl1 := netRate_one_pos p h1
  have hA : 0 < (p.α 1 : ℝ) / netRate p 1 := div_pos (alpha_pos_of_netRate_pos p hl1) hl1
  have hD := runMax_pos p h1
  refine ⟨?_, fun n => ⟨⟨div_pos hl1 (hD _), (div_le_one (hD _)).2 (netRate_one_le_runMax p _)⟩,
    fun θ hθ => ?_, ?_, fun θ hθ => ?_⟩⟩
  · obtain ⟨V, hV, hV1, hlt, heq⟩ := ❰exists_ae_tendsto_cellCount❱ p h1 N hν
    refine ⟨V, fun n hn hnN => ?_, hV1, fun n hn hnN h => ?_, fun n hn hnN h => ?_⟩
    · filter_upwards [hV n hn hnN] with ω hω
      refine ⟨hω.1, hω.2.congr fun t => ?_⟩
      rw [exp_neg]
      ring
    · filter_upwards [hlt n hn hnN h] with ω hω
      rw [hω]
      ring
    · filter_upwards [heq n hn hnN h] with ω hω
      rw [hω]
      ring
  · have h := ❰hasOrderedSmallLimit_approxAmplitude❱ p h1 n hθ
    dsimp only [ProofWanted.Stmt] at h
    rwa [runMax_one] at h
  · exact mul_pos (rpow_pos_of_pos hA _)
      (prod_pos fun i hi => rpow_pos_of_pos (kappa_pos p h1 (mem_Icc.1 hi).1) _)
  · have hκ : ∀ i ∈ Icc 1 n, 0 ≤ kappa p i := fun i hi => (kappa_pos p h1 (mem_Icc.1 hi).1).le
    have hP : 0 ≤ ∏ i ∈ Icc 1 n, kappa p i ^ (runMax p (n + 1) / runMax p i) :=
      prod_nonneg fun i hi => rpow_nonneg (hκ i hi) _
    have hl := hl1.ne'
    have hd := (hD (n + 1)).ne'
    rw [mittagLefflerLaplace, mul_rpow (mul_nonneg (rpow_nonneg hA.le _) hP) hθ,
      mul_rpow (rpow_nonneg hA.le _) hP, ← rpow_mul hA.le,
      show runMax p (n + 1) / netRate p 1 * (netRate p 1 / runMax p (n + 1)) = 1 by
        field_simp,
      rpow_one, ← finsetProd_rpow _ _ fun i hi => rpow_nonneg (hκ i hi) _]
    have hexp : ∀ i ∈ Icc 1 n, (kappa p i ^ (runMax p (n + 1) / runMax p i)) ^
        (netRate p 1 / runMax p (n + 1)) = kappa p i ^ (netRate p 1 / runMax p i) := by
      intro i hi
      rw [← rpow_mul (hκ i hi)]
      congr 1
      have := (hD i).ne'
      field_simp
    rw [prod_congr rfl hexp]
    ring

end WantedExt.Biology.CancerGenomics.SequentialMutantsWanted
