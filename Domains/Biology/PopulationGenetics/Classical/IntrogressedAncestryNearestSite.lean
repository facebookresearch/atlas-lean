/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Classical.IntrogressedGeneFlow
public import MathlibExt.Probability.Combinatorics.RandomSubsetFirst

import CSLibExt.MachineLearning.Regression.LeastSquares
import Mathlib.Tactic

/-!
# Expected introgressed ancestry from the nearest selected site

After a single pulse of admixture, a neutral allele introgressed at frequency `p₀` is purged
together with the deleterious introgressed alleles it is linked to, until recombination moves it
onto a resident background. In the genome-wide model of Jurić, Aeschbacher and Coop (2016), the
`I` exons in a window around a neutral site, ordered by distance (exon `0` the nearest), have
lengths `lᵢ` and recombination fractions `rᵢ` to the site, and exon `i` holds a selected site,
independently of the others, with probability `μ lᵢ`. Only the nearest selected exon matters:
when it is exon `i`, the frequency of the allele after `t` generations follows the first-order
single-pulse model of `IntrogressedGeneFlow.single_pulse_gene_flow` with recombination fraction
`rᵢ`, so for `0 ≤ s < 1` and `rᵢ ∈ [0, 1/2]` it is `p₀ f(rᵢ, s, t)` with the autosomal factor
`f_a` or the X-linked factor `f_X`; when no exon holds a selected site, it stays `p₀`. The
nearest selected exon is the least element of a random subset of the exons
(`MathlibExt.Probability.Combinatorics.RandomSubset.firstElem`), so for `0 ≤ s < 1`,
`rᵢ ∈ [0, 1/2]` and `μ lᵢ ∈ [0, 1]` the expected frequency is `p₀ g` with
`g = ∑ᵢ μ lᵢ ∏_{j < i} (1 - μ lⱼ) f(rᵢ, s, t) + ∏ⱼ (1 - μ lⱼ)`. Fitting `p₀ g` by least squares
to observed frequencies at one or more sites, with the parameters of every site in these ranges,
the initial frequency that minimizes the residual sum of squares for given `s` and `μ` is
`∑ₖ obsₖ gₖ / ∑ₖ gₖ²`, and it is the only one.

## Main definitions

* `geneFlowFactor r s t`, `geneFlowFactorX r s t`: the autosomal and X-linked single-pulse
  factors `f_a(r, s, t)` and `f_X(r, s, t)`.
* `nearestSiteFactor f μ l r s t`: the factor `g`.
* `rss f obs l r t p₀ s μ`: the residual sum of squares over sites.
* `p0Min f obs l r t s μ`: the least-squares initial frequency.

## Main results

* `expected_frequency_and_least_squares`: the law of the nearest selected exon, the expected
  frequency `p₀ g` on an autosome and on the X chromosome, and the least-squares initial
  frequency as the unique minimizer of the residual sum of squares.

## Implementation notes

The factors `f_a` and `f_X` are written as in `IntrogressedGeneFlow.single_pulse_gene_flow`, with
the value `1` when `r + s = 0`, where the source's quotients
`f_a = ([(1 - s)(1 - r)]^t [1 - r - (1 - s)(1 - r)] + r) / (1 - (1 - s)(1 - r))` (its Eq (2)) and
`f_X = (s (1 - 2r/3)^(t + 1) (1 - s)^t + 2r/3) / (1 - (1 - 2r/3)(1 - s))` (its Eq (3)) read `0/0`;
the two forms of `f_a` agree whenever `(1 - s)(1 - r) ≠ 1`. The definitions take every real `r`,
`s`, `μ` and `l`, reading `x / 0` as `0`; the theorem assumes `0 ≤ s < 1`, `rᵢ ∈ [0, 1/2]` and
`μ lᵢ ∈ [0, 1]`. The source's exon holds the selected allele with probability "≈ μl (for
μl ≪ 1)", where `μ` is the probability that an exonic base is under purifying selection and `l`
the length of the exon, and it keeps only the nearest selected site when `μ` and `s` are small;
here, as in the source's Eq (5), exon `i` holds a selected site with probability exactly `μ lᵢ`
and only the nearest selected exon matters.

## References

* I. Jurić, S. Aeschbacher and G. Coop, *The strength of selection against Neanderthal
  introgression*, PLoS Genetics 12 (2016) e1006340, https://doi.org/10.1371/journal.pgen.1006340,
  Methods: "Model" (Eqs (1)–(5)) and "Inference procedure" (Eqs (6)–(7)).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace Domains.Biology.PopulationGenetics.Classical.IntrogressedAncestryNearestSite

/-- **Autosomal single-pulse gene flow factor.** For real numbers $r$ and $s$ and a natural number
$t$, the number $f_a(r, s, t) = 1$ if $r + s = 0$, and otherwise
$f_a(r, s, t) = c^t + r (1 - c^t) / (1 - c)$ with $c = (1 - s)(1 - r)$, with $x / 0$ read as $0$.

Source: introduced here, for the autosomal factor $f_a(r, s, t)$ of I. Jurić, S. Aeschbacher and G.
Coop, *The strength of selection against Neanderthal introgression*, PLoS Genetics 12 (2016)
e1006340, Methods ("Model"), Eq (2), which is stated there for the recombination rate $r$ between a
neutral and a selected autosomal locus, the heterozygote viability $1 - s$ and the time $t$ in
generations since admixture. -/
noncomputable def geneFlowFactor (r s : ℝ) (t : ℕ) : ℝ :=
  if r + s = 0 then 1 else
    ((1 - s) * (1 - r)) ^ t + r * ((1 - ((1 - s) * (1 - r)) ^ t) / (1 - (1 - s) * (1 - r)))

/-- **X-linked single-pulse gene flow factor.** For real numbers $r$ and $s$ and a natural number
$t$, the number $f_X(r, s, t) = 1$ if $r + s = 0$, and otherwise
$f_X(r, s, t) = \bigl(s (1 - 2r/3)^{t + 1} (1 - s)^t + 2r/3\bigr) /
\bigl(1 - (1 - s)(1 - 2r/3)\bigr)$, with $x / 0$ read as $0$.

Source: introduced here, for the X-linked factor $f_X(r, s, t)$ of I. Jurić, S. Aeschbacher and G.
Coop, *The strength of selection against Neanderthal introgression*, PLoS Genetics 12 (2016)
e1006340, Methods ("Model"), Eq (3), which is stated there for a neutral and a selected locus in the
non-pseudo-autosomal region of the X chromosome, the recombination rate $r$ between them in females,
the relative fitness $1 - s$ of heterozygous females and hemizygous males carrying the deleterious
allele and the time $t$ in generations since admixture. -/
noncomputable def geneFlowFactorX (r s : ℝ) (t : ℕ) : ℝ :=
  if r + s = 0 then 1 else
    (s * (1 - (2 / 3 : ℝ) * r) ^ (t + 1) * (1 - s) ^ t + (2 / 3 : ℝ) * r) /
      (1 - (1 - s) * (1 - (2 / 3 : ℝ) * r))

/-- **Nearest-selected-exon factor.** For a function `f : ℝ → ℝ → ℕ → ℝ`, a natural number `I`, a
real number $\mu$, real numbers $l_i$ and $r_i$ for $i \in \{0, \dots, I - 1\}$, a real number $s$
and a natural number $t$, the number
$g = \sum_i \mu l_i \prod_{j < i} (1 - \mu l_j)\,f(r_i, s, t) + \prod_j (1 - \mu l_j)$.

Source: introduced here, for the factor $g_\ell(r, s, t, \mu)$ of I. Jurić, S. Aeschbacher and G.
Coop, *The strength of selection against Neanderthal introgression*, PLoS Genetics 12 (2016)
e1006340, Methods ("Model"), Eq (5), which is stated there for the $I_\ell$ exons in a window around
a neutral site $\ell$, ordered by distance, with lengths $l_i$ in base pairs and recombination rates
$r_i$ to the site, the probability $\mu$ that an exonic base is under purifying selection, and for
`f` the autosomal factor of Eq (2) or the X-linked factor of Eq (3). -/
noncomputable def nearestSiteFactor (f : ℝ → ℝ → ℕ → ℝ) {I : ℕ} (μ : ℝ) (l r : Fin I → ℝ)
    (s : ℝ) (t : ℕ) : ℝ :=
  ∑ i, μ * l i * (∏ j ∈ Iio i, (1 - μ * l j)) * f (r i) s t + ∏ j, (1 - μ * l j)

/-- **Residual sum of squares of the nearest-selected-exon model.** For a function
`f : ℝ → ℝ → ℕ → ℝ`, natural numbers `n` and `I k` for `k < n`, real numbers $\mathrm{obs}_k$ for
`k < n` and `l k i` and `r k i` for `k < n` and `i < I k`, a natural number $t$ and real numbers
$p_0$, $s$ and $\mu$, the number $\sum_k (\mathrm{obs}_k - p_0 g_k)^2$, where $g_k$ =
`nearestSiteFactor f μ (l k) (r k) s t`.

Source: introduced here, for the residual sum of squares $\mathrm{RSS}$ of I. Jurić, S. Aeschbacher
and G. Coop, *The strength of selection against Neanderthal introgression*, PLoS Genetics 12 (2016)
e1006340, Methods ("Inference procedure"), Eq (6), which is stated there for the observed
frequencies $p_{\ell,n}$ of introgressed alleles at $n_l$ sites and the factors $g_\ell$ of Eq (5).
-/
noncomputable def rss (f : ℝ → ℝ → ℕ → ℝ) {n : ℕ} {I : Fin n → ℕ} (obs : Fin n → ℝ)
    (l r : (k : Fin n) → Fin (I k) → ℝ) (t : ℕ) (p₀ s μ : ℝ) : ℝ :=
  ∑ k, (obs k - p₀ * nearestSiteFactor f μ (l k) (r k) s t) ^ 2

/-- **Least-squares initial frequency of the nearest-selected-exon model.** For `f`, `obs`, `l`,
`r` and `t` as in `rss` and real numbers $s$ and $\mu$, the number
$\bigl(\sum_k \mathrm{obs}_k\,g_k\bigr) / \sum_k g_k^2$, where $g_k$ =
`nearestSiteFactor f μ (l k) (r k) s t`, with $x / 0$ read as $0$.

Source: introduced here, for the initial frequency $p_{0,\min}(s, \mu)$ of I. Jurić, S. Aeschbacher
and G. Coop, *The strength of selection against Neanderthal introgression*, PLoS Genetics 12 (2016)
e1006340, Methods ("Inference procedure"), Eq (7), which is stated there for the observed
frequencies and the factors $g_\ell$ of Eq (6). -/
noncomputable def p0Min (f : ℝ → ℝ → ℕ → ℝ) {n : ℕ} {I : Fin n → ℕ} (obs : Fin n → ℝ)
    (l r : (k : Fin n) → Fin (I k) → ℝ) (t : ℕ) (s μ : ℝ) : ℝ :=
  (∑ k, obs k * nearestSiteFactor f μ (l k) (r k) s t) /
    ∑ k, nearestSiteFactor f μ (l k) (r k) s t ^ 2

section SinglePulse

variable {p₀ r s : ℝ}

-- The single-pulse frequency of `IntrogressedGeneFlow.single_pulse_gene_flow` is `p₀` times the
-- factors above.
theorem single_pulse_frequency (hp₀ : p₀ ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 (1 / 2))
    (hs : s ∈ Set.Ico 0 1) (linkedA escapedA linkedX escapedX : ℕ → ℝ)
    (hPulseA : linkedA 0 = p₀ ∧ escapedA 0 = 0) (hPulseX : linkedX 0 = p₀ ∧ escapedX 0 = 0)
    (hStepA : ∀ t, linkedA (t + 1) = (1 - s) * (1 - r) * linkedA t ∧
      escapedA (t + 1) = escapedA t + r * linkedA t)
    (hStepX : ∀ t, linkedX (t + 1) = (1 - s) * (1 - (2 / 3 : ℝ) * r) * linkedX t ∧
      escapedX (t + 1) = escapedX t + (2 / 3 : ℝ) * r * linkedX t) (t : ℕ) :
    linkedA t + escapedA t = p₀ * geneFlowFactor r s t ∧
      linkedX t + escapedX t = p₀ * geneFlowFactorX r s t :=
  (IntrogressedGeneFlow.single_pulse_gene_flow p₀ r s hp₀ hr hs linkedA escapedA linkedX
    escapedX hPulseA hPulseX hStepA hStepX).1 t

-- For `r + s > 0`, the retention factor `(1 - s)(1 - q)` lies in `(0, 1)`.
private theorem retention_mem_Ioo {q : ℝ} (hq : q ∈ Set.Icc 0 (1 / 2)) (hs : s ∈ Set.Ico 0 1)
    (h : 0 < q + s) : 0 < (1 - s) * (1 - q) ∧ (1 - s) * (1 - q) < 1 := by
  refine ⟨mul_pos (by linarith [hs.2]) (by linarith [hq.2]), ?_⟩
  nlinarith [mul_nonneg hq.1 (show 0 ≤ 1 - s by linarith [hs.2]), hq.1, hs.1]

-- For `r ∈ [0, 1/2]` and `0 ≤ s < 1` both factors are positive.
theorem geneFlowFactor_pos (hr : r ∈ Set.Icc 0 (1 / 2)) (hs : s ∈ Set.Ico 0 1) (t : ℕ) :
    0 < geneFlowFactor r s t := by
  unfold geneFlowFactor
  split_ifs with h
  · exact one_pos
  · have hpos : 0 < r + s := lt_of_le_of_ne (add_nonneg hr.1 hs.1) (Ne.symm h)
    obtain ⟨hc0, hc1⟩ := retention_mem_Ioo hr hs (by linarith)
    have hct : 0 < ((1 - s) * (1 - r)) ^ t := pow_pos hc0 t
    have hct1 : ((1 - s) * (1 - r)) ^ t ≤ 1 := pow_le_one₀ hc0.le hc1.le
    have hterm : 0 ≤ r * ((1 - ((1 - s) * (1 - r)) ^ t) / (1 - (1 - s) * (1 - r))) :=
      mul_nonneg hr.1 (div_nonneg (by linarith) (by linarith))
    linarith

theorem geneFlowFactorX_pos (hr : r ∈ Set.Icc 0 (1 / 2)) (hs : s ∈ Set.Ico 0 1) (t : ℕ) :
    0 < geneFlowFactorX r s t := by
  unfold geneFlowFactorX
  split_ifs with h
  · exact one_pos
  · have hpos : 0 < r + s := lt_of_le_of_ne (add_nonneg hr.1 hs.1) (Ne.symm h)
    have hq : (2 / 3 : ℝ) * r ∈ Set.Icc 0 (1 / 2) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hqs : 0 < (2 / 3 : ℝ) * r + s := by
      rcases eq_or_lt_of_le hr.1 with h0 | h0
      · rw [← h0] at hpos ⊢
        linarith
      · linarith [hs.1]
    obtain ⟨hc0, hc1⟩ := retention_mem_Ioo hq hs hqs
    have h1q : 0 < 1 - (2 / 3 : ℝ) * r := by linarith [hr.2]
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hnum : 0 < s * (1 - (2 / 3 : ℝ) * r) ^ (t + 1) * (1 - s) ^ t + (2 / 3 : ℝ) * r := by
      rcases eq_or_lt_of_le hs.1 with h0 | h0
      · rw [← h0]
        simp only [zero_mul, zero_add]
        linarith
      · have := mul_pos (mul_pos h0 (pow_pos h1q (t + 1))) (pow_pos h1s t)
        linarith [hr.1]
    exact div_pos hnum (by linarith)

end SinglePulse

section Factor

variable {I : ℕ} {μ : ℝ} {l : Fin I → ℝ}

-- The probabilities that exon `i` is the nearest selected exon and that no exon is selected sum
-- to one.
theorem sum_weight_add_prod (μ : ℝ) (l : Fin I → ℝ) :
    ∑ i, μ * l i * ∏ j ∈ Iio i, (1 - μ * l j) + ∏ j, (1 - μ * l j) = 1 := by
  have h := prod_sub_ordered univ (fun _ : Fin I => (1 : ℝ)) fun i => μ * l i
  simp only [prod_const_one, mul_one, filter_gt_eq_Iio] at h
  linarith

-- With all `μ lᵢ ∈ [0, 1]` and every `f(rᵢ, s, t)` positive, the factor `g` is positive.
theorem nearestSiteFactor_pos {f : ℝ → ℝ → ℕ → ℝ} {r : Fin I → ℝ} {s : ℝ} {t : ℕ}
    (hq : ∀ i, μ * l i ∈ Set.Icc 0 1) (hf : ∀ i, 0 < f (r i) s t) :
    0 < nearestSiteFactor f μ l r s t := by
  have hw : ∀ i, 0 ≤ μ * l i * ∏ j ∈ Iio i, (1 - μ * l j) := fun i =>
    mul_nonneg (hq i).1 (prod_nonneg fun j _ => by linarith [(hq j).2])
  have hW : 0 ≤ ∏ j, (1 - μ * l j) := prod_nonneg fun j _ => by linarith [(hq j).2]
  have hsum := sum_weight_add_prod μ l
  unfold nearestSiteFactor
  by_cases hall : ∀ i, μ * l i * ∏ j ∈ Iio i, (1 - μ * l j) = 0
  · have h0 : ∑ i, μ * l i * ∏ j ∈ Iio i, (1 - μ * l j) = 0 := sum_eq_zero fun i _ => hall i
    have h0' : ∑ i, μ * l i * (∏ j ∈ Iio i, (1 - μ * l j)) * f (r i) s t = 0 :=
      sum_eq_zero fun i _ => by rw [hall i, zero_mul]
    rw [h0']
    linarith
  · obtain ⟨i, hi⟩ := not_forall.1 hall
    have hipos : 0 < μ * l i * ∏ j ∈ Iio i, (1 - μ * l j) := lt_of_le_of_ne (hw i) (Ne.symm hi)
    have hle : μ * l i * (∏ j ∈ Iio i, (1 - μ * l j)) * f (r i) s t ≤
        ∑ i, μ * l i * (∏ j ∈ Iio i, (1 - μ * l j)) * f (r i) s t :=
      single_le_sum (f := fun i => μ * l i * (∏ j ∈ Iio i, (1 - μ * l j)) * f (r i) s t)
        (fun j _ => mul_nonneg (hw j) (hf j).le) (mem_univ i)
    have := mul_pos hipos (hf i)
    linarith

end Factor

section LeastSquares

open Matrix

-- Least squares through the origin, from the normal equations of
-- `Cslib.MachineLearning.LeastSquares`: if `∑ₖ gₖ² ≠ 0`, then `p` minimizes
-- `p ↦ ∑ₖ (obsₖ - p gₖ)²` if and only if `p = ∑ₖ obsₖ gₖ / ∑ₖ gₖ²`.
private theorem sum_sq_le_iff {n : ℕ} (obs g : Fin n → ℝ) (hg : ∑ k, g k ^ 2 ≠ 0) (p : ℝ) :
    (∀ p', ∑ k, (obs k - p * g k) ^ 2 ≤ ∑ k, (obs k - p' * g k) ^ 2) ↔
      p = (∑ k, obs k * g k) / ∑ k, g k ^ 2 := by
  set X : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun k _ => g k with hX
  have hrss : ∀ θ : Fin 1 → ℝ,
      Cslib.MachineLearning.LeastSquares.rss X obs θ = ∑ k, (obs k - θ 0 * g k) ^ 2 := by
    intro θ
    rw [Cslib.MachineLearning.LeastSquares.rss_eq_sum]
    refine sum_congr rfl fun k _ => ?_
    simp [hX, Matrix.mulVec, dotProduct, mul_comm]
  have hnormal : ∀ θ : Fin 1 → ℝ, Xᵀ *ᵥ (X *ᵥ θ) = Xᵀ *ᵥ obs ↔
      θ 0 * ∑ k, g k ^ 2 = ∑ k, obs k * g k := by
    intro θ
    constructor
    · intro h
      have h0 := congrFun h 0
      simp only [hX, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_one] at h0
      calc θ 0 * ∑ k, g k ^ 2 = ∑ k, g k * (g k * θ 0) := by
            rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
        _ = ∑ k, g k * obs k := h0
        _ = ∑ k, obs k * g k := sum_congr rfl fun k _ => mul_comm _ _
    · intro h
      funext i
      fin_cases i
      simp only [hX, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_one]
      calc ∑ k, g k * (g k * θ 0) = θ 0 * ∑ k, g k ^ 2 := by
            rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
        _ = ∑ k, obs k * g k := h
        _ = ∑ k, g k * obs k := sum_congr rfl fun k _ => mul_comm _ _
  have hiff := Cslib.MachineLearning.LeastSquares.rss_le_iff_normal X obs fun _ => p
  rw [hnormal] at hiff
  simp only [hrss] at hiff
  rw [eq_div_iff hg, ← hiff]
  constructor
  · intro h θ
    exact h (θ 0)
  · intro h p'
    exact h fun _ => p'

end LeastSquares

/-- **Introgressed frequency from the nearest selected exon, and its least-squares fit.** Let a
neutral allele be introgressed at frequency `p₀ ∈ [0, 1]`, let `0 ≤ s < 1`, and let the `I` exons
around its site, ordered by distance (exon `0` the nearest), have lengths `lᵢ` and recombination
fractions `rᵢ ∈ [0, 1/2]` to the site. Let each exon hold a selected site independently with
probability `qᵢ = μ lᵢ ∈ [0, 1]` (the law `randomSubsetLaw q` of the indicators `ω` of the
selected exons). Assume that only the nearest selected exon matters: when it is exon `i`, the
frequency of the allele after `t` generations is that of the first-order single-pulse model of
`IntrogressedGeneFlow.single_pulse_gene_flow` with recombination fraction `rᵢ`, namely
`linkedA i t + escapedA i t` on an autosome and `linkedX i t + escapedX i t` on the X chromosome,
where these sequences start at `p₀` and `0` and satisfy the recurrences of that model; when no
exon holds a selected site, it is `p₀`. Then:
* exon `i` is the nearest selected exon with probability `μ lᵢ ∏_{j < i} (1 - μ lⱼ)`, and no exon
  holds a selected site with probability `∏ⱼ (1 - μ lⱼ)`;
* for every `t`, the expected frequency is `p₀ g`, with
  `g = nearestSiteFactor geneFlowFactor μ l r s t` on an autosome and
  `g = nearestSiteFactor geneFlowFactorX μ l r s t` on the X chromosome;
* for `n ≥ 1` sites with observed frequencies `obs`, exons at every site `k` with lengths
  `L k i` and recombination fractions `R k i ∈ [0, 1/2]`, every `t`, every `s' ∈ [0, 1)` and
  every `μ'` with all `μ' L k i ∈ [0, 1]`, and for `f` either factor, a real number `p` minimizes
  `p ↦ rss f obs L R t p s' μ'` if and only if `p = p0Min f obs L R t s' μ'`.

In the source, `μ` is the probability that an exonic base is under purifying selection, `lᵢ` is
the length of exon `i` in base pairs, an exon holds the selected allele with probability "≈ μl
(for μl ≪ 1)", located in the middle of the exon, only the nearest selected exonic site is kept,
for small `μ` and `s`, and the window around the site is 1 cM.

Source: I. Jurić, S. Aeschbacher and G. Coop, *The strength of selection against Neanderthal
introgression*, PLoS Genetics 12 (2016) e1006340, Methods: "Model", Eqs (1), (4) and (5), and the
probability that the `i`-th exon holds the nearest selected site, for the first two items, and
"Inference procedure", Eqs (6) and (7), for the third; the uniqueness of the minimizer, from the
positivity of the factors `g`, is derived here. -/
theorem expected_frequency_and_least_squares {I : ℕ} {p₀ s μ : ℝ} (hp₀ : p₀ ∈ Set.Icc 0 1)
    (hs : s ∈ Set.Ico 0 1) {l r : Fin I → ℝ} (hr : ∀ i, r i ∈ Set.Icc 0 (1 / 2))
    (q : Fin I → unitInterval) (hq : ∀ i, (q i : ℝ) = μ * l i)
    (linkedA escapedA linkedX escapedX : Fin I → ℕ → ℝ)
    (hPulseA : ∀ i, linkedA i 0 = p₀ ∧ escapedA i 0 = 0)
    (hPulseX : ∀ i, linkedX i 0 = p₀ ∧ escapedX i 0 = 0)
    (hStepA : ∀ i t, linkedA i (t + 1) = (1 - s) * (1 - r i) * linkedA i t ∧
      escapedA i (t + 1) = escapedA i t + r i * linkedA i t)
    (hStepX : ∀ i t, linkedX i (t + 1) = (1 - s) * (1 - (2 / 3 : ℝ) * r i) * linkedX i t ∧
      escapedX i (t + 1) = escapedX i t + (2 / 3 : ℝ) * r i * linkedX i t) :
    (∀ i, (randomSubsetLaw q).real {ω | firstElem ω = some i} =
        μ * l i * ∏ j ∈ Iio i, (1 - μ * l j)) ∧
    (randomSubsetLaw q).real {ω | firstElem ω = none} = ∏ j, (1 - μ * l j) ∧
    (∀ t, ∫ ω, (firstElem ω).elim p₀ (fun i => linkedA i t + escapedA i t) ∂randomSubsetLaw q =
        p₀ * nearestSiteFactor geneFlowFactor μ l r s t) ∧
    (∀ t, ∫ ω, (firstElem ω).elim p₀ (fun i => linkedX i t + escapedX i t) ∂randomSubsetLaw q =
        p₀ * nearestSiteFactor geneFlowFactorX μ l r s t) ∧
    (∀ {n : ℕ} {J : Fin n → ℕ} (obs : Fin n → ℝ) (L R : (k : Fin n) → Fin (J k) → ℝ) (t : ℕ)
        (s' μ' p : ℝ), 0 < n → s' ∈ Set.Ico 0 1 → (∀ k i, μ' * L k i ∈ Set.Icc 0 1) →
        (∀ k i, R k i ∈ Set.Icc 0 (1 / 2)) →
        ((∀ p', rss geneFlowFactor obs L R t p s' μ' ≤ rss geneFlowFactor obs L R t p' s' μ') ↔
          p = p0Min geneFlowFactor obs L R t s' μ') ∧
        ((∀ p', rss geneFlowFactorX obs L R t p s' μ' ≤ rss geneFlowFactorX obs L R t p' s' μ') ↔
          p = p0Min geneFlowFactorX obs L R t s' μ')) := by
  obtain ⟨hsome, hnone⟩ := randomSubsetLaw_real_firstElem q
  have hfreq := fun i t => single_pulse_frequency hp₀ (hr i) hs (linkedA i) (escapedA i)
    (linkedX i) (escapedX i) (hPulseA i) (hPulseX i) (hStepA i) (hStepX i) t
  -- The expectation of the frequency, for either chromosome.
  have hexp : ∀ (P : Fin I → ℝ) (f : ℝ → ℝ → ℕ → ℝ) (t : ℕ), (∀ i, P i = p₀ * f (r i) s t) →
      ∫ ω, (firstElem ω).elim p₀ P ∂randomSubsetLaw q = p₀ * nearestSiteFactor f μ l r s t := by
    intro P f t hP
    have h := integral_comp_firstElem q fun o => o.elim p₀ P
    simp only [Option.elim_some, Option.elim_none] at h
    rw [h, nearestSiteFactor, mul_add, mul_sum]
    simp only [hq, hP]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring
  refine ⟨fun i => by rw [hsome i, hq]; simp only [hq], by rw [hnone]; simp only [hq],
    fun t => hexp _ geneFlowFactor t fun i => (hfreq i t).1,
    fun t => hexp _ geneFlowFactorX t fun i => (hfreq i t).2, ?_⟩
  intro n J obs L R t s' μ' p hn hs' hL hR
  -- Both factors are positive, so the factors `gₖ` of the sites are positive.
  have hg : ∀ f : ℝ → ℝ → ℕ → ℝ, (∀ r, r ∈ Set.Icc (0 : ℝ) (1 / 2) → 0 < f r s' t) →
      ∑ k, nearestSiteFactor f μ' (L k) (R k) s' t ^ 2 ≠ 0 := by
    intro f hf
    have hk : ∀ k, 0 < nearestSiteFactor f μ' (L k) (R k) s' t := fun k =>
      nearestSiteFactor_pos (hL k) fun i => hf _ (hR k i)
    have h0 : (⟨0, hn⟩ : Fin n) ∈ univ := mem_univ _
    exact (sum_pos (fun k _ => pow_pos (hk k) 2) ⟨_, h0⟩).ne'
  exact ⟨sum_sq_le_iff obs _ (hg _ fun r hr' => geneFlowFactor_pos hr' hs' t) p,
    sum_sq_le_iff obs _ (hg _ fun r hr' => geneFlowFactorX_pos hr' hs' t) p⟩

end Domains.Biology.PopulationGenetics.Classical.IntrogressedAncestryNearestSite
