/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Synthetic control estimator under a linear factor model

A panel of units $i = 0, \dots, J$ observed in periods $t = 0, \dots, T - 1$, of which only unit
$0$ is exposed to an intervention, from period $T_0$ on (`Panel`): its treatment indicator, the
effects of the intervention and the observed outcomes; the linear factor model of the outcomes
without the intervention (`Panel.FactorModel`); the pre-intervention characteristics $X_1$ of the
exposed unit and $X_0$ of the control units; the discrepancy $\|X_1 - X_0 W\|_V$ of a synthetic
control $W$, a point of the standard simplex on the control units; the synthetic control weights,
which minimize it; and the synthetic control estimator of the effects on unit $0$.

## Main results

* `exists_isSyntheticControlWeights`: with at least one control unit, weights minimizing the
  discrepancy over the standard simplex exist, for every square matrix $V$.
* `Panel.exists_factorModel_const_iff`: a factor model whose common factors do not depend on the
  period is a fixed-effects model, and every fixed-effects model is a factor model with one common
  factor equal to $1$.

## Implementation notes

* Indices start at $0$: the source's unit $i$ and period $t$ are unit $i - 1$ and period $t - 1$
  here, so the exposed unit is unit $0$, the control units are units $1, \dots, J$, the
  pre-intervention periods are $0, \dots, T_0 - 1$ and the intervention starts in period $T_0$.
  The weight of control unit $j + 1$ is the $j$-th weight of a point of the standard simplex on
  $\{0, \dots, J - 1\}$.
* Random quantities are functions of the outcome $\omega$ of a sample space $\Omega$; a nonrandom
  quantity is a function that does not depend on $\omega$. In the factor model the common factor
  $\delta_t$, the coefficients $\theta_t$ and the common factors $\lambda_t$ are nonrandom, as in
  the source's Appendix B, while the covariates, the loadings and the shocks may depend on
  $\omega$; only the shocks are required to be integrable with integral $0$. The synthetic
  control weights are computed outcome by outcome, so they are random as well.
* The source takes $1 \le T_0 < T$ and a symmetric positive semidefinite $V$. The definitions
  here need neither: they take any $T_0 \le T$ (so that the pre-intervention periods are periods
  of the panel) and any square matrix $V$, with $\sqrt{x}$ read as $0$ for $x < 0$, which for a
  positive semidefinite $V$ never occurs.
* The characteristics are indexed by `Fin r ⊕ Fin M`: the $r$ covariates, then the $M$
  pre-intervention combinations, $k = r + M$ in all.

## References

* [A. Abadie, A. Diamond and J. Hainmueller, *Synthetic control methods for comparative case
  studies: estimating the effect of California's tobacco control program* (§2.2, pp. 494–495,
  §2.3, p. 496, and Appendix B, pp. 503–504)][abadie2010synthetic]
-/

@[expose] public section

open MeasureTheory Convexity Matrix

namespace Domains.Economics.SyntheticControl

variable {Ω : Type*} {J T r : ℕ}

/-- **Synthetic control panel.** Units $i \in \{0, \dots, J\}$ observed in periods
$t \in \{0, \dots, T - 1\}$, of which only unit $0$ is exposed to an intervention, from period
$T_0$ on, for a number $T_0 \le T$ of pre-intervention periods; for every unit $i$, period $t$ and
outcome $\omega$ of a sample space $\Omega$, the potential outcomes $Y^I_{it}(\omega)$ with the
intervention and $Y^N_{it}(\omega)$ without it, real numbers; and for every unit $i$ its covariates
$Z_i(\omega) \in \mathbb{R}^r$, a single vector, the same with and without the intervention.

Source: introduced here, for the panel of [A. Abadie, A. Diamond and J. Hainmueller, *Synthetic
control methods for comparative case studies: estimating the effect of California's tobacco control
program* (§2.2, pp. 494–495)][abadie2010synthetic], which is stated there with units
$1, \dots, J + 1$, periods $1, \dots, T$, unit $1$ exposed from period $T_0 + 1$ on,
$1 \le T_0 < T$, and the assumption that $Y^I_{it} = Y^N_{it}$ for every unit $i$ in the periods
$t \le T_0$. -/
structure Panel (Ω : Type*) (J T r : ℕ) where
  /-- The number $T_0$ of pre-intervention periods. -/
  T₀ : ℕ
  /-- The pre-intervention periods are periods of the panel. -/
  T₀_le : T₀ ≤ T
  /-- The potential outcome $Y^I_{it}(\omega)$ of unit $i$ in period $t$ with the intervention. -/
  outcomeWith : Fin (J + 1) → Fin T → Ω → ℝ
  /-- The potential outcome $Y^N_{it}(\omega)$ of unit $i$ in period $t$ without the
  intervention. -/
  outcomeWithout : Fin (J + 1) → Fin T → Ω → ℝ
  /-- The $l$-th covariate $Z_{il}(\omega)$ of unit $i$. -/
  covariate : Fin (J + 1) → Fin r → Ω → ℝ

namespace Panel

variable (p : Panel Ω J T r)

/-- **Treatment indicator of a synthetic control panel.** In a panel of units $0, \dots, J$ and
periods $0, \dots, T - 1$ in which only unit $0$ is exposed to an intervention, from period $T_0$
on, the indicator $D_{it}$ of unit $i$ being exposed in period $t$: $D_{it} = 1$ if $i = 0$ and
$t \ge T_0$, and $D_{it} = 0$ otherwise.

Source: [A. Abadie, A. Diamond and J. Hainmueller, *Synthetic control methods for comparative case
studies: estimating the effect of California's tobacco control program*
(§2.2, p. 495)][abadie2010synthetic],
with unit $1$ exposed in the periods $t > T_0$ of $1, \dots, T$. -/
def treatment (i : Fin (J + 1)) (t : Fin T) : ℝ :=
  if i = 0 ∧ p.T₀ ≤ (t : ℕ) then 1 else 0

/-- **Effect of the intervention in a synthetic control panel.** For a unit $i$, a period $t$ and
an outcome $\omega$ of the sample space, the difference
$\alpha_{it}(\omega) = Y^I_{it}(\omega) - Y^N_{it}(\omega)$ of the potential outcomes of unit $i$
in period $t$ with and without the intervention.

Source: [A. Abadie, A. Diamond and J. Hainmueller, *Synthetic control methods for comparative case
studies: estimating the effect of California's tobacco control program*
(§2.2, p. 495)][abadie2010synthetic]. -/
def effect (i : Fin (J + 1)) (t : Fin T) (ω : Ω) : ℝ :=
  p.outcomeWith i t ω - p.outcomeWithout i t ω

/-- **Observed outcome in a synthetic control panel.** In a panel of units $0, \dots, J$ and periods
$0, \dots, T - 1$ in which only unit $0$ is exposed to an intervention, from period $T_0$ on, for a
unit $i$, a period $t$ and an outcome $\omega$ of the sample space,
$Y_{it}(\omega) = Y^N_{it}(\omega) + \alpha_{it}(\omega) D_{it}$, where $Y^N_{it}(\omega)$ is the
potential outcome without the intervention,
$\alpha_{it}(\omega) = Y^I_{it}(\omega) - Y^N_{it}(\omega)$ the effect of the intervention and
$D_{it}$ the treatment indicator, $1$ if $i = 0$ and $t \ge T_0$ and $0$ otherwise.

Source: [A. Abadie, A. Diamond and J. Hainmueller, *Synthetic control methods for comparative case
studies: estimating the effect of California's tobacco control program*
(§2.2, p. 495)][abadie2010synthetic]. -/
def outcome (i : Fin (J + 1)) (t : Fin T) (ω : Ω) : ℝ :=
  p.outcomeWithout i t ω + p.effect i t ω * p.treatment i t

/-- **Linear factor model of a synthetic control panel.** For a measure $P$ on the sample space
$\Omega$ and a number $F$ of common factors, a decomposition of the potential outcomes without the
intervention as

$$Y^N_{it}(\omega) = \delta_t + \theta_t Z_i(\omega) + \lambda_t \mu_i(\omega) +
\varepsilon_{it}(\omega)$$

for every unit $i$, period $t$ and outcome $\omega$, with a nonrandom common factor
$\delta_t \in \mathbb{R}$, a nonrandom $1 \times r$ row of coefficients $\theta_t$ of the
covariates $Z_i(\omega) \in \mathbb{R}^r$, a nonrandom $1 \times F$ row of common factors
$\lambda_t$, an $F \times 1$ column of factor loadings $\mu_i(\omega)$, which may depend on the
outcome $\omega$, and transitory shocks $\varepsilon_{it}$ that are integrable with
$\int \varepsilon_{it} \, dP = 0$ (mean zero when $P$ is a probability measure).

Source: introduced here, for the factor model of [A. Abadie, A. Diamond and J. Hainmueller,
*Synthetic control methods for comparative case studies: estimating the effect of California's
tobacco control program* (§2.2, equation (1), p. 495, and Appendix B,
pp. 503–504)][abadie2010synthetic], which is stated there for a common factor $\delta_t$,
coefficients $\theta_t$, common factors $\lambda_t$ and loadings $\mu_i$ that are not observed
and for shocks $\varepsilon_{it}$ with mean zero. -/
structure FactorModel [MeasurableSpace Ω] (P : Measure Ω) (F : ℕ) where
  /-- The common factor $\delta_t$ of period $t$. -/
  commonFactor : Fin T → ℝ
  /-- The coefficient $\theta_{tl}$ of the $l$-th covariate in period $t$. -/
  coefficient : Fin T → Fin r → ℝ
  /-- The $f$-th common factor $\lambda_{tf}$ of period $t$. -/
  factor : Fin T → Fin F → ℝ
  /-- The loading $\mu_{if}(\omega)$ of unit $i$ on the $f$-th common factor. -/
  loading : Fin (J + 1) → Fin F → Ω → ℝ
  /-- The transitory shock $\varepsilon_{it}(\omega)$ of unit $i$ in period $t$. -/
  shock : Fin (J + 1) → Fin T → Ω → ℝ
  /-- The potential outcomes without the intervention follow the factor model. -/
  outcomeWithout_eq : ∀ i t ω, p.outcomeWithout i t ω = commonFactor t +
    ∑ l, coefficient t l * p.covariate i l ω + ∑ f, factor t f * loading i f ω + shock i t ω
  /-- Every shock is integrable. -/
  integrable_shock : ∀ i t, Integrable (shock i t) P
  /-- Every shock has integral $0$. -/
  integral_shock : ∀ i t, ∫ ω, shock i t ω ∂P = 0

/-- **Pre-intervention combination of outcomes.** In a panel whose periods $0, \dots, T_0 - 1$ come
before an intervention, which starts in period $T_0$, for coefficients $k_0, \dots, k_{T_0 - 1}$,
one for each pre-intervention period, the combination
$\bar Y^k_i(\omega) = \sum_{s=0}^{T_0 - 1} k_s Y_{is}(\omega)$ of the observed outcomes
$Y_{is}(\omega)$ of unit $i$ before the intervention.

Source: [A. Abadie, A. Diamond and J. Hainmueller, *Synthetic control methods for comparative case
studies: estimating the effect of California's tobacco control program*
(§2.3, p. 496)][abadie2010synthetic],
with periods $1, \dots, T_0$ before the intervention. -/
def preCombination (k : Fin p.T₀ → ℝ) (i : Fin (J + 1)) (ω : Ω) : ℝ :=
  ∑ s, k s * p.outcome i (Fin.castLE p.T₀_le s) ω

/-- **Pre-intervention characteristics of a unit.** In a panel whose periods $0, \dots, T_0 - 1$
come before an intervention, which starts in period $T_0$, for $M$ vectors of coefficients
$K_m = (k_{m0}, \dots, k_{m, T_0 - 1})$, $m = 1, \dots, M$, one coefficient for each
pre-intervention period, the vector
$(Z_i(\omega)', \bar Y^{K_1}_i(\omega), \dots, \bar Y^{K_M}_i(\omega))'$ of the $r$ covariates of
unit $i$ followed by its $M$ pre-intervention combinations of observed outcomes
$\bar Y^{K_m}_i(\omega) = \sum_{s=0}^{T_0 - 1} k_{ms} Y_{is}(\omega)$, with $k = r + M$ entries.

Source: [A. Abadie, A. Diamond and J. Hainmueller, *Synthetic control methods for comparative case
studies: estimating the effect of California's tobacco control program*
(§2.3, p. 496)][abadie2010synthetic]. -/
def characteristics {M : ℕ} (K : Fin M → Fin p.T₀ → ℝ) (i : Fin (J + 1)) (ω : Ω) :
    Fin r ⊕ Fin M → ℝ :=
  Sum.elim (fun l => p.covariate i l ω) (fun m => p.preCombination (K m) i ω)

/-- **Characteristics of the exposed unit.** In a panel of units $0, \dots, J$ in which only unit
$0$ is exposed to an intervention, which starts in period $T_0$ after the pre-intervention periods
$0, \dots, T_0 - 1$, for $M$ vectors of coefficients $K_m = (k_{m0}, \dots, k_{m, T_0 - 1})$,
$m = 1, \dots, M$, one coefficient for each pre-intervention period, the vector
$X_1(\omega) = (Z_0(\omega)', \bar Y^{K_1}_0(\omega), \dots, \bar Y^{K_M}_0(\omega))'$ of the $r$
covariates of the exposed unit $0$ and its $M$ pre-intervention combinations of observed outcomes
$\bar Y^{K_m}_0(\omega) = \sum_{s=0}^{T_0 - 1} k_{ms} Y_{0s}(\omega)$, a vector with $k = r + M$
entries.

Source: [A. Abadie, A. Diamond and J. Hainmueller, *Synthetic control methods for comparative case
studies: estimating the effect of California's tobacco control program*
(§2.3, p. 496)][abadie2010synthetic]. -/
def treatedCharacteristics {M : ℕ} (K : Fin M → Fin p.T₀ → ℝ) (ω : Ω) : Fin r ⊕ Fin M → ℝ :=
  p.characteristics K 0 ω

/-- **Characteristics of the control units.** In a panel of units $0, \dots, J$ in which only unit
$0$ is exposed to an intervention, which starts in period $T_0$ after the pre-intervention periods
$0, \dots, T_0 - 1$, for $M$ vectors of coefficients $K_m = (k_{m0}, \dots, k_{m, T_0 - 1})$,
$m = 1, \dots, M$, one coefficient for each pre-intervention period, the $k \times J$ matrix
$X_0(\omega)$, $k = r + M$, whose column for control unit $j + 1$, $j \in \{0, \dots, J - 1\}$, is
the vector $(Z_{j+1}(\omega)', \bar Y^{K_1}_{j+1}(\omega), \dots, \bar Y^{K_M}_{j+1}(\omega))'$ of
its $r$ covariates and its $M$ pre-intervention combinations of observed outcomes
$\bar Y^{K_m}_{j+1}(\omega) = \sum_{s=0}^{T_0 - 1} k_{ms} Y_{j+1, s}(\omega)$.

Source: [A. Abadie, A. Diamond and J. Hainmueller, *Synthetic control methods for comparative case
studies: estimating the effect of California's tobacco control program*
(§2.3, p. 496)][abadie2010synthetic]. -/
def controlCharacteristics {M : ℕ} (K : Fin M → Fin p.T₀ → ℝ) (ω : Ω) :
    Matrix (Fin r ⊕ Fin M) (Fin J) ℝ :=
  Matrix.of fun c j => p.characteristics K j.succ ω c

end Panel

section Weights

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- **Discrepancy of a synthetic control.** For finite sets $\kappa$ of characteristics and $\iota$
of control units, a point
$W$ of the standard simplex on $\iota$ (weights $w_j \ge 0$, $j \in \iota$, with
$\sum_j w_j = 1$), a vector $X_1 \in \mathbb{R}^\kappa$ of characteristics of the exposed unit, a
$\kappa \times \iota$ matrix $X_0$ of characteristics of the control units and a
$\kappa \times \kappa$ real matrix $V$, the discrepancy
$\|X_1 - X_0 W\|_V = \sqrt{(X_1 - X_0 W)' V (X_1 - X_0 W)}$, with $\sqrt{x}$ read as $0$ for
$x < 0$.

Source: introduced here, for the discrepancy of [A. Abadie, A. Diamond and J. Hainmueller,
*Synthetic control methods for comparative case studies: estimating the effect of California's
tobacco control program* (§2.3, p. 496)][abadie2010synthetic], which is stated there for a symmetric
positive semidefinite $V$. -/
noncomputable def discrepancy (V : Matrix κ κ ℝ) (X₁ : κ → ℝ) (X₀ : Matrix κ ι ℝ)
    (W : StdSimplex ℝ ι) : ℝ :=
  √((X₁ - X₀ *ᵥ ⇑W.weights) ⬝ᵥ (V *ᵥ (X₁ - X₀ *ᵥ ⇑W.weights)))

/-- **Synthetic control weights.** For finite sets $\kappa$ of characteristics and $\iota$ of
control units, a vector
$X_1 \in \mathbb{R}^\kappa$ of characteristics of the exposed unit, a $\kappa \times \iota$ matrix
$X_0$ of characteristics of the control units and a $\kappa \times \kappa$ real matrix $V$, a
point $W^*$ of the standard simplex on $\iota$ (weights $w^*_j \ge 0$ with $\sum_j w^*_j = 1$) is
a vector of synthetic control weights when it minimizes
$\|X_1 - X_0 W\|_V = \sqrt{(X_1 - X_0 W)' V (X_1 - X_0 W)}$ over all points $W$ of the standard
simplex, with $\sqrt{x}$ read as $0$ for $x < 0$.

Source: introduced here, for the weights of [A. Abadie, A. Diamond and J. Hainmueller, *Synthetic
control methods for comparative case studies: estimating the effect of California's tobacco control
program* (§2.3, p. 496)][abadie2010synthetic], which are defined there for a symmetric positive
semidefinite $V$. -/
def IsSyntheticControlWeights (V : Matrix κ κ ℝ) (X₁ : κ → ℝ) (X₀ : Matrix κ ι ℝ)
    (W : StdSimplex ℝ ι) : Prop :=
  ∀ W' : StdSimplex ℝ ι, discrepancy V X₁ X₀ W ≤ discrepancy V X₁ X₀ W'

-- The discrepancy is continuous on the standard simplex.
theorem continuous_discrepancy (V : Matrix κ κ ℝ) (X₁ : κ → ℝ) (X₀ : Matrix κ ι ℝ) :
    Continuous (discrepancy V X₁ X₀) := by
  have hw : Continuous fun W : StdSimplex ℝ ι => ⇑W.weights :=
    continuous_pi fun j => StdSimplex.continuous_weights_apply ℝ j
  have hd : Continuous fun W : StdSimplex ℝ ι => X₁ - X₀ *ᵥ ⇑W.weights :=
    continuous_const.sub (continuous_const.matrix_mulVec hw)
  exact Real.continuous_sqrt.comp (hd.dotProduct (continuous_const.matrix_mulVec hd))

/-- **Synthetic control weights exist.** For a finite set $\kappa$ of characteristics and a finite
nonempty set $\iota$ of control units, every
vector $X_1 \in \mathbb{R}^\kappa$, every $\kappa \times \iota$ real matrix $X_0$ and every
$\kappa \times \kappa$ real matrix $V$, some point $W^*$ of the standard simplex on $\iota$
(weights $w^*_j \ge 0$ with $\sum_j w^*_j = 1$) minimizes
$\|X_1 - X_0 W\|_V = \sqrt{(X_1 - X_0 W)' V (X_1 - X_0 W)}$ over the standard simplex, with
$\sqrt{x}$ read as $0$ for $x < 0$.

Source: derived here, for the minimization of
[A. Abadie, A. Diamond and J. Hainmueller, *Synthetic control methods for comparative case
studies: estimating the effect of California's tobacco control program*
(§2.3, p. 496)][abadie2010synthetic],
which is stated there for a symmetric positive semidefinite $V$. -/
theorem exists_isSyntheticControlWeights [Nonempty ι] (V : Matrix κ κ ℝ) (X₁ : κ → ℝ)
    (X₀ : Matrix κ ι ℝ) : ∃ W : StdSimplex ℝ ι, IsSyntheticControlWeights V X₁ X₀ W := by
  obtain ⟨W, -, hW⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := StdSimplex ℝ ι))
    (continuous_discrepancy V X₁ X₀).continuousOn
  exact ⟨W, fun W' => hW (Set.mem_univ W')⟩

end Weights

namespace Panel

variable (p : Panel Ω J T r)

/-- **Synthetic control estimator.** In a panel of units $0, \dots, J$ and periods $0, \dots, T - 1$
in which only unit $0$ is exposed to an intervention, which starts in period $T_0$ after the
pre-intervention periods $0, \dots, T_0 - 1$, for weights $W(\omega)$ in the standard simplex on the
control units $1, \dots, J$, chosen for every outcome $\omega$ of the sample space (the weight of
control unit $j + 1$ is $w_j(\omega) \ge 0$, $j \in \{0, \dots, J - 1\}$, and
$\sum_j w_j(\omega) = 1$), the value
$\hat\alpha_{0t}(\omega) = Y_{0t}(\omega) - \sum_{j=0}^{J-1} w_j(\omega) Y_{j+1, t}(\omega)$ in
period $t$, where $Y_{it}(\omega)$ is the observed outcome of unit $i$: its potential outcome
$Y^I_{it}(\omega)$ with the intervention if $i = 0$ and $t \ge T_0$, and its potential outcome
$Y^N_{it}(\omega)$ without it otherwise. When, for every $\omega$, $W(\omega)$ minimizes

$$\|X_1(\omega) - X_0(\omega) W\|_V =
\sqrt{(X_1(\omega) - X_0(\omega) W)' V (X_1(\omega) - X_0(\omega) W)}$$

over the standard simplex, where $X_1(\omega)$ is the vector of characteristics of the exposed unit
$0$ and $X_0(\omega)$ the $k \times J$ matrix of those of the control units (each unit's $r$
covariates followed by $M$ combinations $\sum_{s=0}^{T_0 - 1} k_{ms} Y_{is}(\omega)$ of its
pre-intervention observed outcomes, for $M$ vectors of coefficients
$K_m = (k_{m0}, \dots, k_{m, T_0 - 1})$, and $k = r + M$), $V$ is a $k \times k$ real matrix and
$\sqrt{x}$ is read as $0$ for $x < 0$, this is the synthetic control estimator of the effect
$\alpha_{0t} = Y^I_{0t} - Y^N_{0t}$ of the intervention on unit $0$ in a period $t \ge T_0$, the
difference of its potential outcomes with and without the intervention; the formula is defined
for every period and all weights.

Source: introduced here, for the estimator of [A. Abadie, A. Diamond and J. Hainmueller, *Synthetic
control methods for comparative case studies: estimating the effect of California's tobacco control
program* (§2.2, p. 495, and §2.3, p. 496)][abadie2010synthetic], which is defined there for the
periods $t \in \{T_0 + 1, \dots, T\}$, with synthetic control weights for a symmetric positive
semidefinite $V$. -/
def estimator (W : Ω → StdSimplex ℝ (Fin J)) (t : Fin T) (ω : Ω) : ℝ :=
  p.outcome 0 t ω - ∑ j, (W ω).weights j * p.outcome j.succ t ω

-- With at least one control unit, synthetic control weights can be chosen for every outcome.
theorem exists_syntheticControlWeights [NeZero J] {M : ℕ} (K : Fin M → Fin p.T₀ → ℝ)
    (V : Matrix (Fin r ⊕ Fin M) (Fin r ⊕ Fin M) ℝ) :
    ∃ W : Ω → StdSimplex ℝ (Fin J), ∀ ω, IsSyntheticControlWeights V
      (p.treatedCharacteristics K ω) (p.controlCharacteristics K ω) (W ω) :=
  ⟨fun ω => (exists_isSyntheticControlWeights V (p.treatedCharacteristics K ω)
    (p.controlCharacteristics K ω)).choose,
    fun _ => (exists_isSyntheticControlWeights V _ _).choose_spec⟩

-- The observed outcome of a unit before the intervention, or of a control unit, is its outcome
-- without the intervention.
theorem outcome_of_treatment_eq_zero {i : Fin (J + 1)} {t : Fin T} (h : p.treatment i t = 0)
    (ω : Ω) : p.outcome i t ω = p.outcomeWithout i t ω := by
  simp [outcome, h]

-- The observed outcome of the exposed unit from period `T₀` on is its outcome with the
-- intervention.
theorem outcome_zero_of_le {t : Fin T} (ht : p.T₀ ≤ (t : ℕ)) (ω : Ω) :
    p.outcome 0 t ω = p.outcomeWith 0 t ω := by
  simp [outcome, treatment, effect, ht]

theorem treatment_succ (j : Fin J) (t : Fin T) : p.treatment j.succ t = 0 := by
  simp [treatment, Fin.succ_ne_zero]

theorem treatment_of_lt (i : Fin (J + 1)) {t : Fin T} (ht : (t : ℕ) < p.T₀) :
    p.treatment i t = 0 := by
  simp [treatment, Nat.not_le.mpr ht]

-- From period `T₀` on, the estimator minus the effect on the exposed unit is the outcome of unit
-- `0` without the intervention minus the weighted outcomes of the control units.
theorem estimator_sub_effect (W : Ω → StdSimplex ℝ (Fin J)) {t : Fin T} (ht : p.T₀ ≤ (t : ℕ))
    (ω : Ω) : p.estimator W t ω - p.effect 0 t ω =
      p.outcomeWithout 0 t ω - ∑ j, (W ω).weights j * p.outcomeWithout j.succ t ω := by
  simp only [estimator, p.outcome_zero_of_le ht,
    fun j => p.outcome_of_treatment_eq_zero (p.treatment_succ j t), effect]
  ring

/-- **Constant common factors give the fixed-effects model.** For a synthetic control panel with
units $0, \dots, J$, periods $0, \dots, T - 1$, potential outcomes without the intervention
$Y^N_{it}(\omega)$ and covariates $Z_i(\omega) \in \mathbb{R}^r$, and a measure $P$ on the sample
space, the following are equivalent:

1. for some number $F$ of common factors, $Y^N$ follows a linear factor model
   $Y^N_{it}(\omega) = \delta_t + \theta_t Z_i(\omega) + \lambda_t \mu_i(\omega) +
   \varepsilon_{it}(\omega)$, with a nonrandom common factor $\delta_t \in \mathbb{R}$, a
   nonrandom $1 \times r$ row of coefficients $\theta_t$, a nonrandom $1 \times F$ row of common
   factors $\lambda_t$, an $F \times 1$ column of loadings $\mu_i(\omega)$ and shocks
   $\varepsilon_{it}$ that are integrable with $\int \varepsilon_{it} \, dP = 0$, whose common
   factors $\lambda_t = \lambda_s$ are the same in all periods $t$ and $s$;
2. $Y^N$ follows a fixed-effects model
   $Y^N_{it}(\omega) = \delta_t + \theta_t Z_i(\omega) + \eta_i(\omega) +
   \varepsilon_{it}(\omega)$, with a nonrandom common factor $\delta_t \in \mathbb{R}$, a
   nonrandom $1 \times r$ row of coefficients $\theta_t$, a unit effect
   $\eta_i(\omega) \in \mathbb{R}$ that does not depend on the period and shocks
   $\varepsilon_{it}$ that are integrable with $\int \varepsilon_{it} \, dP = 0$.

The covariates, the loadings, the unit effects and the shocks may depend on the outcome $\omega$.

Source: [A. Abadie, A. Diamond and J. Hainmueller, *Synthetic control methods for comparative case
studies: estimating the effect of California's tobacco control program*
(§2.2, p. 495)][abadie2010synthetic],
which obtains the difference-in-differences (fixed-effects) model by taking $\lambda_t$ constant in
$t$ in equation (1); the converse is derived here. -/
theorem exists_factorModel_const_iff [MeasurableSpace Ω] (P : Measure Ω) :
    (∃ (F : ℕ) (m : p.FactorModel P F), ∀ t s, m.factor t = m.factor s) ↔
      ∃ (δ : Fin T → ℝ) (θ : Fin T → Fin r → ℝ) (η : Fin (J + 1) → Ω → ℝ)
        (ε : Fin (J + 1) → Fin T → Ω → ℝ),
        (∀ i t ω, p.outcomeWithout i t ω =
          δ t + ∑ l, θ t l * p.covariate i l ω + η i ω + ε i t ω) ∧
        (∀ i t, Integrable (ε i t) P) ∧ ∀ i t, ∫ ω, ε i t ω ∂P = 0 := by
  constructor
  · rintro ⟨F, m, hm⟩
    refine ⟨m.commonFactor, m.coefficient,
      fun i ω => if h : 0 < T then ∑ f, m.factor ⟨0, h⟩ f * m.loading i f ω else 0, m.shock,
      fun i t ω => ?_, m.integrable_shock, m.integral_shock⟩
    have hT : 0 < T := Nat.zero_lt_of_lt t.isLt
    simp only [m.outcomeWithout_eq, hT, ↓reduceDIte, hm t ⟨0, hT⟩]
  · rintro ⟨δ, θ, η, ε, hY, hint, hzero⟩
    refine ⟨1, ⟨δ, θ, fun _ _ => 1, fun i _ ω => η i ω, ε, fun i t ω => ?_, hint, hzero⟩,
      fun _ _ => rfl⟩
    simp [hY]

end Panel

end Domains.Economics.SyntheticControl
