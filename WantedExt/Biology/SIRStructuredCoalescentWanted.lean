/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open MeasureTheory Finset

namespace WantedExt.Biology.SIRStructuredCoalescentWanted

noncomputable section

/-- SIR jump intensities from $x = (S, I)$ to `y` at time `t`: $\beta(t) S I$ for an infection $y =
(S - 1, I + 1)$ when $S > 0$, $\gamma(t) I$ for a removal $y = (S, I - 1)$ when $I > 0$, and $0$ for
every other pair. The infection convention is $\beta(t) S I$, without division by the population
size; in a closed population of size `N` the unrecorded removed count is $N - S - I$. -/
def sirJumpRate (β γ : ℝ → ℝ) (t : ℝ) (x y : ℕ × ℕ) : ℝ :=
  if 0 < x.1 ∧ y = (x.1 - 1, x.2 + 1) then β t * x.1 * x.2
  else if 0 < x.2 ∧ y = (x.1, x.2 - 1) then γ t * x.2
  else 0

/-- The structured-coalescent pair intensity is twice the infection intensity divided by
`I²`. Its interpretation requires positive infectious counts. -/
def pairRate (β γ : ℝ → ℝ) (S I : ℝ → ℕ) (t : ℝ) : ℝ :=
  2 * sirJumpRate β γ t (S t, I t) (S t - 1, I t + 1) / (I t : ℝ) ^ 2

/-- A serially sampled genealogy: $n \ge 2$ sequences sampled at times $s_1 < \dots < s_m$ ($m \ge
1$), with $\mathrm{samples}(j) > 0$ sequences at $s_j$ and `n` in total; coalescent times $c_1 <
\dots < c_{n-1}$, none equal to a sampling time, with $c_1 < s_1$, followed by $c_n = s_m$, the
terminal sampling time ($c_{n-1} < c_n$). The lineage count $l(t)$ is the number of sequences
sampled at times $\ge t$ minus the number of coalescent times $c_k > t$ with $k \le n - 1$; at a
coalescent time it is the count on the descendant side, and $l(c_k) \ge 2$ for $k \le n - 1$. For $2
\le k \le n$, the interval $[c_{k-1}, c_k]$ is cut at exactly the sampling times strictly inside it
into $\mathrm{segments}(k)$ pieces, on whose interiors `l` equals $\mathrm{segment\_lineages}(k,
i)$. Sampling endpoints do not affect the interval integrals. -/
structure SerialGenealogy where
  n : ℕ
  m : ℕ
  n_ge : 2 ≤ n
  m_pos : 0 < m
  s : ℕ → ℝ
  c : ℕ → ℝ
  sampling_order : StrictMonoOn s (↑(Icc 1 m) : Set ℕ)
  coalescent_order : StrictMonoOn c (↑(Icc 1 n) : Set ℕ)
  terminal : c n = s m
  root_before_samples : c 1 < s 1
  samples : ℕ → ℕ
  samples_pos : ∀ j ∈ Icc 1 m, 0 < samples j
  samples_sum : ∑ j ∈ Icc 1 m, samples j = n
  distinct_events : ∀ j ∈ Icc 1 m, ∀ k ∈ Icc 1 (n - 1), s j ≠ c k
  l : ℝ → ℕ
  lineage_count : ∀ t, l t =
    (∑ j ∈ Icc 1 m, if t ≤ s j then samples j else 0) -
      ((Icc 1 (n - 1)).filter fun k => t < c k).card
  event_lineages : ∀ k ∈ Icc 1 (n - 1), 2 ≤ l (c k)
  segments : ℕ → ℕ
  cut : ℕ → ℕ → ℝ
  segment_lineages : ℕ → ℕ → ℕ
  segments_pos : ∀ k ∈ Icc 2 n, 0 < segments k
  cut_start : ∀ k ∈ Icc 2 n, cut k 0 = c (k - 1)
  cut_end : ∀ k ∈ Icc 2 n, cut k (segments k) = c k
  cut_order : ∀ k ∈ Icc 2 n, StrictMonoOn (cut k) (↑(Icc 0 (segments k)) : Set ℕ)
  cuts_are_samples : ∀ k ∈ Icc 2 n, ∀ i ∈ Ioo 0 (segments k),
    ∃ j ∈ Icc 1 m, cut k i = s j
  samples_are_cuts : ∀ k ∈ Icc 2 n, ∀ j ∈ Icc 1 m,
    s j ∈ Set.Ioo (c (k - 1)) (c k) → ∃ i ∈ Ioo 0 (segments k), cut k i = s j
  constant_lineages : ∀ k ∈ Icc 2 n, ∀ i ∈ range (segments k),
    ∀ t ∈ Set.Ioo (cut k i) (cut k (i + 1)), l t = segment_lineages k i

/-- Coalescent rate of the inhomogeneous pure-death approximation: $\binom{l(t)}{2} \cdot
\mathrm{pairRate}(t)$, the number of pairs among the $l(t)$ lineages times the pair intensity, that
is $\binom{l(t)}{2} \cdot 2 \beta(t) S(t) / I(t)$ when $I(t) > 0$. Each event merges one pair and
reduces the number of ancestral lineages by one, between fixed sampling events. -/
def coalescentRate (β γ : ℝ → ℝ) (S I : ℝ → ℕ) (g : SerialGenealogy)
    (t : ℝ) : ℝ :=
  (g.l t).choose 2 * pairRate β γ S I t

/-- Conditional no-event survival on an interval, characterized by the integrated forward
equation `q(t) = 1 - ∫ rate(u) q(u) du`. This accommodates jumps in the intensity. -/
def IsPureDeathSurvival (rate q : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn q (Set.Icc a b) ∧
    IntervalIntegrable (fun u => rate u * q u) volume a b ∧
    ∀ t ∈ Set.Icc a b, q t = 1 - ∫ u in a..t, rate u * q u

/-- Event factors times conditional no-event factors, in the source's indexing convention:
the event of interval `k` is evaluated at its left coalescent endpoint `c (k-1)`. This is
a density in event times, rather than a probability of a singleton genealogy. -/
def pureDeathLikelihood (rate : ℝ → ℝ) (q : ℕ → ℝ → ℝ) (g : SerialGenealogy) : ℝ :=
  ∏ k ∈ Icc 2 g.n, rate (g.c (k - 1)) * q k (g.c k)

/-- Length of the intersection of two time intervals; used for the common refinement of
the sampling partition and the epidemic time grid. -/
def overlapLength (a b u v : ℝ) : ℝ := max 0 (min b v - max a u)

/-- **SIR structured-coalescent likelihood for serial samples**
(Tang, Dudas, Bedford and Minin, Section 2.1). Fix a population size $N > 0$, a serially sampled
genealogy (coalescent times $c_1 < \dots < c_{n-1}$, terminal sampling time $c_n = s_m$, lineage
count $l(t)$, and, for $2 \le k \le n$, cuts $c_{k-1} = \mathrm{cut}(k, 0) < \dots < \mathrm{cut}(k,
\mathrm{segments}(k)) = c_k$ with lineage counts $\mathrm{segment\_lineages}(k, i)$ on the pieces)
and a time grid $c_1 = \mathrm{grid}(0) < \mathrm{grid}(1) < \dots < \mathrm{grid}(J) = c_n$ with
$J > 0$. Take any family of SIR trajectories $S, I$ (counts) and rates $\beta, \gamma$ with this
genealogy such that, for every `t` in $[c_1, c_n]$, $S(t) + I(t) \le N$, $I(t) > 0$, $\beta(t) \ge
0$ and $\gamma(t) \ge 0$, and $S, I, \beta, \gamma$ are constant on each cell $[\mathrm{grid}(j),
\mathrm{grid}(j+1))$, $j < J$. Write $\lambda(t) = \binom{l(t)}{2} \cdot \mathrm{pairRate}(t)$ for
the coalescent rate. Assume that for each $2 \le k \le n$ the function $q_k$ is continuous on
$[c_{k-1}, c_k]$, $\lambda \cdot q_k$ is integrable there and $q_k(t) = 1 - \int_{c_{k-1}}^{t}
\lambda(u) q_k(u)\,du$ for `t` in that interval, and that the genealogy density equals $C \cdot
\prod_{k=2}^{n} \lambda(c_{k-1}) \cdot q_k(c_k)$ for one constant $C > 0$ that does not depend on
the trajectory. Then, for every `t` in $[c_1, c_n]$, the jump intensity from $(S(t), I(t))$ to
$(S(t) - 1, I(t) + 1)$ is $\beta(t) S(t) I(t)$, the one to $(S(t), I(t) - 1)$ is $\gamma(t) I(t)$,
and $\lambda(t) = \binom{l(t)}{2} \cdot 2 \beta(t) S(t) / I(t)$; for one constant $C > 0$ that does
not depend on the trajectory, the density equals $C \cdot \prod_{k=2}^{n} \binom{l(c_{k-1})}{2}
\cdot (2 \beta(c_{k-1}) S(c_{k-1}) / I(c_{k-1})) \cdot \exp(-\sum_{i < \mathrm{segments}(k)}
\int_{\mathrm{cut}(k, i)}^{\mathrm{cut}(k, i+1)} \binom{\mathrm{segment\_lineages}(k, i)}{2} \cdot 2
\beta(u) S(u) / I(u)\,du)$; each of these integrals equals $\sum_{j < J} \lvert [\mathrm{cut}(k, i),
\mathrm{cut}(k, i+1)] \cap [\mathrm{grid}(j), \mathrm{grid}(j+1)] \rvert \cdot
\binom{\mathrm{segment\_lineages}(k, i)}{2} \cdot 2 \beta(\mathrm{grid}(j)) S(\mathrm{grid}(j)) /
I(\mathrm{grid}(j))$; and, for every constant $b > 0$ and every `t` in $[c_1, c_n]$,
$\mathrm{Ne}(t) = I(t) / (2 b N)$ is positive and the coalescent rate with `S` replaced by `N` and
`β` by `b` is exactly Kingman's rate $\binom{l(t)}{2} / \mathrm{Ne}(t)$.

The source states the density up to proportionality for a regular grid $t_0 < \dots < t_T$ with $t_0
< c_1$ and $t_T > s_m$, and the reduction to Kingman's coalescent as an approximation when $S(t)
\approx N$ and `β` is constant, with effective population size $I(t) / (2 \beta N)$ (Section 2.1,
Eq. (1), Eq. (2) and the sentence after Eq. (1)); no approximation error is stated here.

Source: M. Tang, G. Dudas, T. Bedford and V. N. Minin, "Fitting stochastic epidemic models
to gene genealogies using linear noise approximation", arXiv:1902.08877 (2019), Section 2.1,
https://doi.org/10.48550/arXiv.1902.08877; published in The Annals of Applied Statistics 17
(2023), 1–22, https://doi.org/10.1214/21-aoas1583. -/
theorem_wanted likelihood_eq {P : Type*} (N : ℕ) (hN : 0 < N)
    (g : SerialGenealogy) (S I : P → ℝ → ℕ) (β γ : P → ℝ → ℝ)
    (hClosed : ∀ p t, t ∈ Set.Icc (g.c 1) (g.c g.n) → S p t + I p t ≤ N)
    (hInfectious : ∀ p t, t ∈ Set.Icc (g.c 1) (g.c g.n) → 0 < I p t)
    (hRates : ∀ p t, t ∈ Set.Icc (g.c 1) (g.c g.n) → 0 ≤ β p t ∧ 0 ≤ γ p t)
    (J : ℕ) (hJ : 0 < J) (grid : ℕ → ℝ)
    (hGridStart : grid 0 = g.c 1) (hGridEnd : grid J = g.c g.n)
    (hGridOrder : StrictMonoOn grid (↑(Icc 0 J) : Set ℕ))
    (hGrid : ∀ p, ∀ j ∈ range J, ∀ t ∈ Set.Ico (grid j) (grid (j + 1)),
      S p t = S p (grid j) ∧ I p t = I p (grid j) ∧
      β p t = β p (grid j) ∧ γ p t = γ p (grid j))
    (q : P → ℕ → ℝ → ℝ)
    (hSurvival : ∀ p, ∀ k ∈ Icc 2 g.n,
      IsPureDeathSurvival (coalescentRate (β p) (γ p) (S p) (I p) g)
        (q p k) (g.c (k - 1)) (g.c k))
    (density : P → ℝ)
    (hDensity : ∃ C : ℝ, 0 < C ∧ ∀ p,
      density p = C * pureDeathLikelihood
        (coalescentRate (β p) (γ p) (S p) (I p) g) (q p) g) :
    (∀ p, ∀ t ∈ Set.Icc (g.c 1) (g.c g.n),
      sirJumpRate (β p) (γ p) t (S p t, I p t) (S p t - 1, I p t + 1) =
        β p t * S p t * I p t ∧
      sirJumpRate (β p) (γ p) t (S p t, I p t) (S p t, I p t - 1) =
        γ p t * I p t ∧
      coalescentRate (β p) (γ p) (S p) (I p) g t =
        (g.l t).choose 2 * (2 * β p t * S p t / I p t)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ p, density p = C *
      ∏ k ∈ Icc 2 g.n,
        ((g.l (g.c (k - 1))).choose 2 *
          (2 * β p (g.c (k - 1)) * S p (g.c (k - 1)) / I p (g.c (k - 1)))) *
        Real.exp (-(∑ i ∈ range (g.segments k),
          ∫ u in g.cut k i..g.cut k (i + 1),
            (g.segment_lineages k i).choose 2 * (2 * β p u * S p u / I p u)))) ∧
    (∀ p, ∀ k ∈ Icc 2 g.n, ∀ i ∈ range (g.segments k),
      (∫ u in g.cut k i..g.cut k (i + 1),
        (g.segment_lineages k i).choose 2 * (2 * β p u * S p u / I p u)) =
      ∑ j ∈ range J,
        overlapLength (g.cut k i) (g.cut k (i + 1)) (grid j) (grid (j + 1)) *
          ((g.segment_lineages k i).choose 2 *
            (2 * β p (grid j) * S p (grid j) / I p (grid j)))) ∧
    (∀ p (b : ℝ), 0 < b → ∀ t ∈ Set.Icc (g.c 1) (g.c g.n),
      0 < (I p t : ℝ) / (2 * b * N) ∧
      coalescentRate (fun _ => b) (γ p) (fun _ => N) (I p) g t =
        (g.l t).choose 2 / ((I p t : ℝ) / (2 * b * N)))

end

end WantedExt.Biology.SIRStructuredCoalescentWanted
