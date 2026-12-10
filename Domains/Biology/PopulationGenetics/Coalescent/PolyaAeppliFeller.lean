/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.Dirichlet
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Data.Set.Card

/-!
# Feller diffusion families and the Pólya–Aeppli law

The Feller branching Laplace exponent, the survival rate and geometric parameter of a Feller
diffusion, the two-time family-law predicate, the ancestral labels of a family measure and their
count, the Pólya–Aeppli measure, and the sample ancestor probability.
-/

@[expose] public section

namespace WantedExt.Biology.PolyaAeppliFellerWanted

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

/-- The Feller branching Laplace exponent for drift $\alpha$, elapsed time $r\ge0$
and Laplace variable $q\ge0$:

$$u_r(q)=\frac{q e^{\alpha r}}{1+q\beta(r;\alpha)},\qquad
\beta(r;\alpha)=\frac{e^{\alpha r}-1}{2\alpha}\ (\alpha\ne0),\qquad
\beta(r;0)=r/2.$$

The corresponding generator is $\mathcal L f(x)=x f''(x)/2+\alpha x f'(x)$.
At $r=0$ the value is $q$. The definition accepts all real $\alpha,r,q$;
outside the stated time and Laplace domains it is a totalized formula, with division by
zero equal to zero. -/
noncomputable def fellerLaplaceExponent (α r q : ℝ) : ℝ :=
  q * Real.exp (α * r) /
    (1 + q * (if α = 0 then r / 2 else (Real.exp (α * r) - 1) / (2 * α)))

/-- The rate $\mu(t;\alpha)$ of families surviving to elapsed time $t>0$, per unit
initial ancestral mass, for real drift $\alpha$:

$$\mu(t;\alpha)=\frac{2\alpha e^{\alpha t}}{e^{\alpha t}-1}\ (\alpha\ne0),\qquad
\mu(t;0)=2/t.$$

The critical branch is the continuous limit as $\alpha\to0$ for $t>0$
(not proved by this definition).
The formula is defined for every real $t$ with division by zero equal to zero;
at $t=0$ its value is zero, not a finite survival rate. -/
noncomputable def fellerMu (α t : ℝ) : ℝ :=
  if α = 0 then 2 / t else 2 * α * Real.exp (α * t) / (Real.exp (α * t) - 1)

/-- The Pólya–Aeppli geometric parameter for real drift $\alpha$ and times
$0<s\le t$:

$$p(s,t;\alpha)=\frac{e^{\alpha s}-e^{\alpha t}}{1-e^{\alpha t}}\ (\alpha\ne0),\qquad
p(s,t;0)=1-s/t.$$

On this domain $0\le p<1$, and $s=t$ gives $p=0$ (facts not proved by this definition).
The critical branch is the continuous limit as $\alpha\to0$ (not proved by this definition).
All three arguments are real in the definition; outside the stated domain the formula
is totalized using division by zero equal to zero, without a geometric-law interpretation. -/
noncomputable def fellerP (α s t : ℝ) : ℝ :=
  if α = 0 then 1 - s / t
  else (Real.exp (α * s) - Real.exp (α * t)) / (1 - Real.exp (α * t))

/-- The two-time family-law predicate for a Feller diffusion of real drift $\alpha$
started at mass $x_0$. With a probability measure `P`, $x_0\ge0$, $r\ge0$ and $s>0$,
`X : Ω → ℝ≥0` is the mass at time $r$ and `F : Ω → FiniteMeasure ℝ` records the
mass at time $r+s$ descended from ancestral labels at time $r$.

The predicate requires measurability of `X` and `F`. For each nonnegative Laplace
variable $q$, it specifies
$\mathbb E_P[e^{-qX}]=e^{-x_0 u_r(q)}$.
For each bounded nonnegative measurable function $f$ on the labels and each measurable
set $B$ of masses, it equates the integrals over $\{X\in B\}$ of
$e^{-\int f\,dF}$ and $e^{-\int_{(0,X]}u_s(f(a))\,da}$.
This is the conditional branching Laplace functional with Lebesgue labels in $(0,X]$;
its atoms are surviving ancestral families. Here
$u_v(q)$ is `fellerLaplaceExponent α v q`, with generator
$\mathcal L f(x)=x f''(x)/2+\alpha x f'(x)$.
The predicate itself accepts an arbitrary measure `P` and real $x_0,r,s$;
the probability and parameter assumptions above are needed for this interpretation. -/
def IsFellerFamilyLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ≥0) (F : Ω → FiniteMeasure ℝ) (α x₀ r s : ℝ) : Prop :=
  Measurable X ∧ Measurable F ∧
  (∀ q : ℝ≥0, (∫ ω, Real.exp (-(q : ℝ) * X ω) ∂P) =
    Real.exp (-x₀ * fellerLaplaceExponent α r q)) ∧
  (∀ (f : ℝ → ℝ≥0), Measurable f → (∃ C : ℝ≥0, ∀ a, f a ≤ C) →
    ∀ B : Set ℝ≥0, MeasurableSet B →
      (∫ ω in X ⁻¹' B, Real.exp (-(∫ a, (f a : ℝ) ∂(F ω : Measure ℝ))) ∂P) =
      ∫ ω in X ⁻¹' B, Real.exp (-(∫ a in Ioc 0 (X ω : ℝ),
        fellerLaplaceExponent α s (f a))) ∂P)

/-- For a finite measure `F` on real ancestral labels, the set
$\{a\in\mathbb R:F(\{a\})>0\}$ of atoms with positive descendant mass.
It does not count any nonatomic part of `F`. Under the Feller family law at positive
elapsed time, these atoms represent surviving ancestral families. -/
def ancestorLabels (F : FiniteMeasure ℝ) : Set ℝ :=
  {a | 0 < (F : Measure ℝ) {a}}

/-- The cardinality of `ancestorLabels F`, the positive-mass atoms of a finite family
measure `F`. It is zero when `F` is zero (extinction). `Set.ncard` also returns zero
when the label set is infinite. Under the hypotheses of `feller_ancestor_laws` that
infinite-set case is a null event, so the count represents the whole-population
ancestor number almost surely
(this is the first conclusion of the wanted statement `feller_ancestor_laws`, not yet proved). -/
noncomputable def wholeAncestorCount (F : FiniteMeasure ℝ) : ℕ :=
  (ancestorLabels F).ncard

/-- The geometric compound Poisson measure on $\mathbb N$, with nonnegative Poisson
mean $\nu$ and geometric parameter $p\in[0,1]$.
For $p<1$, take $N\sim\operatorname{Poisson}(\nu)$ independent of i.i.d. shifted
geometric variables $M_i$ with
$\mathbb P(M_i=m)=(1-p)p^{m-1}$ for $m\ge1$, and form $\sum_{i=1}^N M_i$.
The empty sum is zero. The construction mixes the finite product measures over $N$;
`unitInterval.symm p` supplies Mathlib's success probability $1-p$, and each geometric
variable is shifted by one. At $p=1$, Mathlib uses a point mass at zero for
`geometricMeasure 0`, so each shifted variable is one and the compound measure is
$\operatorname{Poisson}(\nu)$. -/
noncomputable def polyaAeppliMeasure (ν : ℝ≥0) (p : unitInterval) : Measure ℕ :=
  Measure.sum fun l : ℕ => (poissonMeasure ν {l}) •
    Measure.map (fun m : Fin l → ℕ => ∑ i, (m i + 1))
      (Measure.pi fun _ : Fin l => geometricMeasure (unitInterval.symm p))

/-- The measure value for exactly $j$ distinct real labels in $n$ independent draws
from a normalized finite family measure, averaged conditional on positive total
mass (survival). For a probability measure `P` and measurable `F`, the draws at outcome
$\omega$ have common law $F_\omega/F_\omega(\mathbb R)$ and the averaging measure is
`cond P {ω | 0 < (F ω).mass}`. Thus this is explicitly a conditional-survival sample
ancestor probability, with replacement, when survival has positive probability.

The event is $|\operatorname{range}(a)|=j$ for `a : Fin n → ℝ`, where `n` and `j`
are arbitrary natural numbers. The definition uses extended nonnegative measure values;
it assumes neither normalization of `P` nor measurability of `F` in its signature.
If the conditioning event has measure zero or infinity, `cond` gives the zero measure.
Normalizing a zero family measure
also gives the zero measure; for $n=0$, the empty product is the point mass on the empty
tuple and its label count is zero. -/
noncomputable def sampleAncestorProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Ω → FiniteMeasure ℝ) (n j : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (Measure.pi fun _ : Fin n =>
    ((F ω : Measure ℝ) univ)⁻¹ • (F ω : Measure ℝ))
      {a : Fin n → ℝ | (range a).ncard = j} ∂cond P {ω | 0 < (F ω).mass}

end WantedExt.Biology.PolyaAeppliFellerWanted
