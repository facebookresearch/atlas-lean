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

/-- Off-diagonal SIR jump intensities in a closed population. The infection convention is
`β(t) S I`, without division by the population size; the unrecorded removed count is
`N - S - I` when the trajectory satisfies the closed-population bound. -/
def sirJumpRate (β γ : ℝ → ℝ) (t : ℝ) (x y : ℕ × ℕ) : ℝ :=
  if 0 < x.1 ∧ y = (x.1 - 1, x.2 + 1) then β t * x.1 * x.2
  else if 0 < x.2 ∧ y = (x.1, x.2 - 1) then γ t * x.2
  else 0

/-- The structured-coalescent pair intensity is twice the infection intensity divided by
`I²`. Its interpretation requires positive infectious counts. -/
def pairRate (β γ : ℝ → ℝ) (S I : ℝ → ℕ) (t : ℝ) : ℝ :=
  2 * sirJumpRate β γ t (S t, I t) (S t - 1, I t + 1) / (I t : ℝ) ^ 2

/-- Serial samples and their sampling partition. `c 1, ..., c (n-1)` are the coalescent
times and `c n = s m` is the terminal sampling time. At a coalescent time the lineage count
is on its descendant side. Sampling endpoints do not affect the interval integrals. -/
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

/-- Total intensity of the inhomogeneous pure-death approximation: each event merges one
pair and reduces the number of ancestral lineages by one, between fixed sampling events. -/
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

/-- **SIR structured-coalescent likelihood for serial samples** (Tang, Dudas, Bedford and
Minin, Section 2.1). Condition on an SIR trajectory in a closed population of known size
`N`, with infection rate `β(t) S I` and removal rate `γ(t) I`. In the structured-coalescent
approximation a pair merges at twice the infection intensity divided by `I²`; conditional
survival satisfies `IsPureDeathSurvival`. Thus the total rate is
`choose(l(t), 2) * 2 β(t) S(t) / I(t)`, and the event-time density is proportional to the
product of these rates at `c (k-1)` times the exponentials of the negative integrated hazards
on the sampling subintervals, for `k = 2, ..., n` and `c n = s m`.

The parameter `p` indexes any family of trajectories and parameters with the same observed
genealogy. `hDensity` specifies the generic event/survival factorization, with a positive
omitted factor independent of `p`. It does not assume the exponential integral formula.
`hGrid` supplies one finite time grid for `S`, `I`, `β` and `γ`. Each sampling-subinterval
integral is a finite sum of constant rates times overlap lengths on the common refinement.
Positive `I` prevents totalized division from changing the probabilistic interpretation;
nonnegative rates, feasible lineage counts and the integrated survival equation make the
conditional pure-death model explicit.

The source's `S(t) ≈ N` reduction is stated by freezing the susceptible-count argument at
`N` and the infection parameter at a positive constant `b`: this surrogate has exactly
Kingman's rate `choose(l(t), 2) / Ne(t)`, with positive `Ne(t) = I(t) / (2 b N)`.
The frozen surrogate is evaluated independently of `hClosed`; a closed SIR trajectory with
positive `I` cannot itself have `S = N`. No quantitative approximation error is asserted.

Source: M. Tang, G. Dudas, T. Bedford and V. N. Minin, "Fitting stochastic epidemic models
to gene genealogies using linear noise approximation", arXiv:1902.08877 (2019), Section 2.1,
https://doi.org/10.48550/arXiv.1902.08877; published in The Annals of Applied Statistics 17
(2023), 1–22, https://doi.org/10.1214/21-aoas1583. -/
theorem_wanted likelihood_eq {P : Type*} (N : ℕ) (hN : 0 < N)
    (g : SerialGenealogy) (S I : P → ℝ → ℕ) (β γ : P → ℝ → ℝ)
    (hClosed : ∀ p t, t ∈ Set.Icc (g.c 1) (g.c g.n) → S p t + I p t ≤ N)
    (hInfectious : ∀ p t, t ∈ Set.Icc (g.c 1) (g.c g.n) → 0 < I p t)
    (hRates : ∀ p t, t ∈ Set.Icc (g.c 1) (g.c g.n) → 0 ≤ β p t ∧ 0 ≤ γ p t)
    (hFeasible : ∀ p t, t ∈ Set.Icc (g.c 1) (g.c g.n) → g.l t ≤ I p t)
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
