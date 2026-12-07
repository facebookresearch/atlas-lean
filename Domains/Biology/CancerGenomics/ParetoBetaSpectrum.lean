/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import MathlibExt.Probability.Distributions.ClosedBetaPDF
public import MathlibExt.Probability.Distributions.ParetoScaleMLE

/-!
# Pareto–Beta mixture for an allele-fraction spectrum

For one tumor sample, the observed allele fractions in copy-number-neutral regions lie in
`[0,1]`, but the Type-I Pareto component is a law on the whole half-line starting at its
positive scale. Evaluating its density at observed fractions
is not conditioning it to be at most one. The tail includes its lower endpoint, as in the
Results section; this choice of density representative matters for a likelihood evaluated at
an observed sample minimum. The Beta density uses its one-sided values at zero and one;
a component of weight zero contributes zero even at a singular endpoint.

Source: G. Caravagna, T. Heide, M. J. Williams et al., “Subclonal reconstruction of tumors
by using machine learning and population genetics”, *Nature Genetics* 52 (2020), 898–907,
Results, “Model-based clustering of variant allelic frequencies”, and Online Methods,
“Distributions and likelihood”, “Fitting MOBSTER”, and “Clustering assignments and model
selection”. <https://doi.org/10.1038/s41588-020-0675-5>
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace Domains.Biology.CancerGenomics.ParetoBetaSpectrum

/-- Parameters of the model with `k ≥ 1` Beta components. The mixing proportions are a
probability vector indexed by `none` (Pareto) and `some j` (Beta number `j`); zero weights,
including a vanishing Pareto weight, are allowed. -/
structure Model (k : ℕ) [NeZero k] where
  /-- Positive lower cutoff of the Type-I Pareto law. -/
  scale : {s : ℝ // 0 < s}
  /-- Positive Pareto exponent; the density decays as `x ^ (-(shape + 1))`. -/
  shape : {r : ℝ // 0 < r}
  /-- First positive Beta shape for each cluster. -/
  a : Fin k → {a : ℝ // 0 < a}
  /-- Second positive Beta shape for each cluster. -/
  b : Fin k → {b : ℝ // 0 < b}
  /-- Nonnegative component weights summing to one. -/
  weight : PMF (Option (Fin k))

namespace Model

variable {k : ℕ} [NeZero k] (M : Model k)

/-- For label `none`, the density is $g(x)=r s^r x^{-(r+1)}$ for $s\le x$, zero otherwise,
with scale $s>0$ and shape $r>0$. For `some j` it is the Beta density
$h_j(x)=x^{a_j-1}(1-x)^{b_j-1}/B(a_j,b_j)$ on $(0,1)$, with positive shapes, its one-sided
values at zero and one, and zero outside $[0,1]$.

Source: Caravagna et al., “Subclonal reconstruction of tumors by using machine learning and
population genetics” (2020), Results and Online Methods, “Distributions and likelihood”. -/
def componentPDF : Option (Fin k) → ℝ → ℝ≥0∞
  | none => paretoPDF M.scale M.shape
  | some j => closedBetaPDF (M.a j) (M.b j)

/-- The marginal density on the real line is $p(x)=\sum_c \pi_c f_c(x)$, where $c$ ranges
over the tail and all $k$ Beta labels, $f_c$ is the component density, and the nonnegative
weights sum to one. A zero-weight component contributes zero even at an infinite endpoint. -/
def density (x : ℝ) : ℝ≥0∞ := ∑ j, M.weight j * M.componentPDF j x

/-- For independent observed fractions $x_1,\ldots,x_n$ in $[0,1]$, the conditional likelihood
is $L(x)=\prod_{i=1}^n p(x_i)$, with the *mixture* density evaluated separately at each
observation. Repetitions count with multiplicity; the empty product is one. -/
def likelihood {n : ℕ} (x : Fin n → I) : ℝ≥0∞ := ∏ i, M.density (x i)

/-- Separating the Pareto label from the $k$ Beta labels gives
$p(x)=\pi_{\mathrm{tail}}g(x)+\sum_{j=1}^k \pi_j h_j(x)$, including the single Beta term
when $k=1$. Here $g$ is the Type-I Pareto density and $h_j$ the closed-endpoint Beta density. -/
theorem density_eq (x : ℝ) : M.density x =
    M.weight none * paretoPDF M.scale M.shape x +
      ∑ j, M.weight (some j) * closedBetaPDF (M.a j) (M.b j) x :=
  Fintype.sum_option _

/-- At observations with positive finite density, the log of the joint likelihood is the sum
of log densities used in the information criteria. -/
theorem log_toReal_likelihood {n : ℕ} (x : Fin n → I) (h : ∀ i, M.density (x i) ∈ Set.Ioo 0 ∞) :
    Real.log (M.likelihood x).toReal = ∑ i, Real.log (M.density (x i)).toReal := by
  rw [likelihood, ENNReal.toReal_prod]
  exact Real.log_prod fun i _ => (ENNReal.toReal_pos_iff.mpr (h i)).ne'

/-- On the zero-tail face the likelihood is the product of the Beta-mixture densities. -/
theorem likelihood_without_tail {n : ℕ} (x : Fin n → I) (h : M.weight none = 0) :
    M.likelihood x = ∏ i, ∑ j, M.weight (some j) * closedBetaPDF (M.a j) (M.b j) (x i) := by
  simp only [likelihood, M.density_eq, h, zero_mul, zero_add]

private theorem measurable_componentPDF (j) : Measurable (M.componentPDF j) := by
  cases j with
  | none => exact (measurable_paretoPDFReal _ _).ennreal_ofReal
  | some j => exact measurable_closedBetaPDF _ _

private theorem lintegral_componentPDF (j) : ∫⁻ x, M.componentPDF j x = 1 := by
  cases j with
  | none => exact lintegral_paretoPDF_eq_one M.scale.2 M.shape.2
  | some j =>
    exact (lintegral_congr_ae (closedBetaPDF_ae _ _)).trans
      (lintegral_betaPDF_eq_one (M.a j).2 (M.b j).2)

/-- The mixture integrates to one on the real line, without truncating at one or removing
any part of the Beta densities below the Pareto cutoff. -/
theorem lintegral_density_eq_one : ∫⁻ x, M.density x = 1 := by
  unfold density
  rw [lintegral_finsetSum (f := fun j x => M.weight j * M.componentPDF j x) Finset.univ
    (fun j _ => measurable_const.mul (M.measurable_componentPDF j))]
  simp only [lintegral_const_mul _ (M.measurable_componentPDF _), M.lintegral_componentPDF, mul_one]
  simpa only [tsum_fintype] using M.weight.tsum_coe

/-- Component probabilities conditional on an observation: $z_c(x)=\pi_c f_c(x)/p(x)$,
where $p$ is the mixture density. This row is defined only for $0<p(x)<\infty$; zero density
and singular endpoints of infinite density do not define the ratio. -/
def responsibilities (x : I) (h : M.density x ∈ Set.Ioo 0 ∞) : PMF (Option (Fin k)) :=
  PMF.normalize (fun j => M.weight j * M.componentPDF j x)
    (by simpa only [tsum_fintype, density] using h.1.ne')
    (by simpa only [tsum_fintype, density] using h.2.ne)

/-- Each responsibility is its weighted component density divided by the mixture density. -/
theorem responsibilities_apply (x : I) (h : M.density x ∈ Set.Ioo 0 ∞) (j) :
    M.responsibilities x h j = M.weight j * M.componentPDF j x / M.density x := by
  simp only [responsibilities, PMF.normalize_apply, tsum_fintype, density, div_eq_mul_inv]

end Model

/-- Fixed Pareto cutoff for fitting: the smallest observed frequency of a nonempty sample.
This can serve as a positive Pareto scale only if it is positive. It is not defined as a
maximizer of the mixture likelihood. -/
def sampleCutoff {n : ℕ} (x : Fin (n + 1) → I) : I :=
  (Finset.univ.image x).min' (Finset.univ_nonempty.image x)

/-- The product of Type-I Pareto densities of positive shape at a nonempty sample is
maximized in the positive scale by the sample minimum, when that minimum is positive.
This statement is for the pure Pareto likelihood, not the mixture likelihood. -/
theorem purePareto_scale_max {n : ℕ} (x : Fin (n + 1) → I) {r : ℝ} (hr : 0 < r)
    (hmin : 0 < (sampleCutoff x : ℝ)) :
    IsGreatest ((fun s : ℝ => ∏ i, paretoPDF s r (x i)) '' Set.Ioi 0)
      (∏ i, paretoPDF (sampleCutoff x) r (x i)) := by
  have least : IsLeast (Set.range (fun i => (x i : ℝ))) (sampleCutoff x : ℝ) := by
    constructor
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image x) _)
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro _ ⟨i, rfl⟩
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
  refine ⟨⟨_, hmin, rfl⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact isMaxOn_iff.mp (isMaxOn_prod_paretoPDF _ hr least hmin) s hs

/-- For a nonempty sample let $s=\min_i x_i$. Take any row of component probabilities $z_i$
for each observation (the posterior probabilities in a fitting step), and let $w_i$ be its tail
probability. Put $D=\sum_i w_i$ and $T=\sum_i w_i\log(x_i/s)$. The shape update is `some`
$D/T$ when $s,D,T$ are all positive and `none` otherwise. Equal observations give $T=0$
when $s>0$. This is a fixed-cutoff update, not a joint estimate of scale and shape.

Source: Caravagna et al., “Subclonal reconstruction of tumors by using machine learning and
population genetics” (2020), Online Methods, “Fitting MOBSTER”. -/
def paretoShapeUpdate {n k : ℕ} (x : Fin (n + 1) → I) (z : Fin (n + 1) → PMF (Option (Fin k))) :
    Option ℝ :=
  let s := (sampleCutoff x : ℝ)
  let mass := ∑ i, (z i none).toReal
  let denom := ∑ i, (z i none).toReal * Real.log ((x i : ℝ) / s)
  if 0 < s ∧ 0 < mass ∧ 0 < denom then some (mass / denom) else none

/-- For observations of positive finite mixture density let $w_i$ be the posterior probability
of Beta cluster $j$, and $d=\sum_i w_i$. For $n>0$ this is $n\pi_j^+$, where $\pi_j^+=d/n$
is the updated weight, not the incoming weight used to compute $w_i$. The weighted mean and
variance are $\mu=\sum_i w_i x_i/d$ and $v=\sum_i w_i(x_i-\mu)^2/d$. When $d>0$ and
$0<v<\mu(1-\mu)$, set $c=\mu(1-\mu)/v-1$. The result is `some` $(\mu c,(1-\mu)c)$;
otherwise it is `none`. The source obtains these shapes by matching the Beta mean and
variance to $\mu$ and $v$, not by maximizing the likelihood.

Source: Caravagna et al., “Subclonal reconstruction of tumors by using machine learning and
population genetics” (2020), Online Methods, “Fitting MOBSTER” (Beta mean, variance and
weighted moments), crediting C. Schröder and S. Rahmann, “A hybrid parameter estimation
algorithm for beta mixtures and applications to methylation state classification”, *Algorithms
for Molecular Biology* 12 (2017), 21, <https://doi.org/10.1186/s13015-017-0112-1>. -/
def Model.betaMomentUpdate {n k : ℕ} [NeZero k] (M : Model k) (x : Fin n → I)
    (h : ∀ i, M.density (x i) ∈ Set.Ioo 0 ∞) (j : Fin k) : Option (ℝ × ℝ) :=
  let w i := (M.responsibilities (x i) (h i) (some j)).toReal
  let d := ∑ i, w i
  let μ := (∑ i, w i * (x i : ℝ)) / d
  let v := (∑ i, w i * ((x i : ℝ) - μ) ^ 2) / d
  let c := μ * (1 - μ) / v - 1
  if 0 < d ∧ 0 < v ∧ v < μ * (1 - μ) then some (μ * c, (1 - μ) * c) else none

/-- One row's reduced classification entropy in nats. Write $p_0$ for its tail probability
and $p_j$ for its Beta probabilities. If $\max_j p_j>p_0$, put $q_j=p_j/\sum_l p_l$ over
Betas only and return $-\sum_j q_j\log q_j$, with $0\log 0=0$. Otherwise return zero:
the tail wins ties. With no Beta labels, or zero total Beta mass, no row is retained. -/
def reducedRowEntropy {k : ℕ} (p : PMF (Option (Fin k))) : ℝ :=
  if ∃ j, p none < p (some j) then
    let mass := ∑ j : Fin k, (p (some j)).toReal
    ∑ j : Fin k, Real.negMulLog ((p (some j)).toReal / mass)
  else 0

/-- The model-selection scores compared across numbers of Beta components and tail choices. -/
inductive Criterion where
  /-- Bayesian information criterion: penalize the negative log-likelihood by model size. -/
  | bic
  /-- Integrated classification likelihood: add the entropy of all component assignments. -/
  | icl
  /-- Reduced ICL: add only the renormalized Beta entropies of rows not assigned to the tail. -/
  | reducedICL

/-- For $N=n+1$ observations of positive finite density $p(x_i)$, put
$\mathrm{NLL}=-\sum_i\log p(x_i)$ and $\mathrm{BIC}=2\,\mathrm{NLL}+d\log N$.
With $k$ Beta components, $d=3k+2$ in the tail-included family and $d=3k-1$ in the
tail-free family. The latter requires zero tail weight; the former may fit zero tail weight.
For posterior assignments $z_{ic}$ over *all* labels, ICL is
$\mathrm{BIC}-\sum_i\sum_c z_{ic}\log z_{ic}$, with natural logs and $0\log 0=0$.
Reduced ICL instead adds `reducedRowEntropy` for each row: omit tail maxima (ties included),
and normalize the remaining rows over their Beta components before taking entropy.

Source: Caravagna et al., “Subclonal reconstruction of tumors by using machine learning and
population genetics” (2020), Online Methods, “Clustering assignments and model selection”. -/
def Model.score {n k : ℕ} [NeZero k] (M : Model k) (x : Fin (n + 1) → I)
    (h : ∀ i, M.density (x i) ∈ Set.Ioo 0 ∞) (includeTail : Bool)
    (_hFit : includeTail = false → M.weight none = 0) (criterion : Criterion) : ℝ :=
  let count : ℕ := if includeTail then 3 * k + 2 else 3 * k - 1
  let nll := -(∑ i, Real.log (M.density (x i)).toReal)
  let bic := 2 * nll + count * Real.log (n + 1 : ℕ)
  let z i := M.responsibilities (x i) (h i)
  match criterion with
  | .bic => bic
  | .icl => bic + ∑ i, ∑ j, Real.negMulLog ((z i) j).toReal
  | .reducedICL => bic + ∑ i, reducedRowEntropy (z i)

end Domains.Biology.CancerGenomics.ParetoBetaSpectrum
