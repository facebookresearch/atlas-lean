/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Competitive exclusion by methanogens in a microbial electrolysis cell

The differential-algebraic model of a microbial electrolysis cell of Dudley, Ren and Bortz:
a chemostat-like reactor with substrate `S`, methanogens `X_{m,j}`, electroactive bacteria
`X_{e,j}`, an oxidized mediator `M` and a current `I` fixed by an algebraic voltage balance.
The wanted theorem states that a methanogen with the lowest break-even substrate concentration
excludes every other species, that tied methanogens coexist, and that a species that cannot
break even dies out.

## Main definitions

* `Params`, `Params.Admissible`: the model parameters and the source's assumptions on them.
* `methanogenRate`, `electroactiveRate`: the Monod growth rates.
* `breakEvenMethanogen`, `breakEvenElectroactive`: the break-even substrate concentrations.
* `zeroCurrentMediator`: the mediator level `M₀` at which the voltage balance gives `I = 0`.
* `voltageBalance`, `IsForwardSolution`, `InInitialRegion`: the model's equations and its
  initial region.

## References

* H. J. Dudley, Z. J. Ren and D. M. Bortz, "Competitive exclusion in a DAE model for microbial
  electrolysis cells", *Mathematical Biosciences and Engineering* 17(5) (2020), 6217–6239,
  https://doi.org/10.3934/mbe.2020329.
-/

@[expose] public section

namespace WantedExt.Biology.MicrobialElectrolysisCellWanted

open Filter Real
open scoped Topology ContDiff
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)

/-- **Parameters of the microbial electrolysis cell model.** The methanogens are indexed by
`ιm` and the electroactive bacteria by `ιe`. The internal resistance is a function `Rint` of the
total electroactive concentration $\sum_j X_{e,j}$. -/
structure Params (ιm ιe : Type*) where
  /-- The dilution rate $D$. -/
  D : ℝ
  /-- The influent substrate concentration $S_0$. -/
  S₀ : ℝ
  /-- The maximal growth rate $\mu_{\max,m,j}$ of methanogen $j$. -/
  μmaxM : ιm → ℝ
  /-- The half-saturation constant $K_{S,m,j}$ of methanogen $j$ for the substrate. -/
  KsM : ιm → ℝ
  /-- The decay rate $K_{d,m,j}$ of methanogen $j$. -/
  KdM : ιm → ℝ
  /-- The yield $y_{m,j}$ of methanogen $j$. -/
  yM : ιm → ℝ
  /-- The maximal growth rate $\mu_{\max,e,j}$ of electroactive species $j$. -/
  μmaxE : ιe → ℝ
  /-- The half-saturation constant $K_{S,e,j}$ of electroactive species $j$ for the substrate. -/
  KsE : ιe → ℝ
  /-- The half-saturation constant $K_{M,j}$ of electroactive species $j$ for the mediator. -/
  KmE : ιe → ℝ
  /-- The decay rate $K_{d,e,j}$ of electroactive species $j$. -/
  KdE : ιe → ℝ
  /-- The yield $y_{e,j}$ of electroactive species $j$. -/
  yE : ιe → ℝ
  /-- The constant $\gamma$ of the mediator's replenishment by the current. -/
  γ : ℝ
  /-- The mediator yield $Y_M$. -/
  Ymed : ℝ
  /-- The applied voltage minus the counter-electromotive force, $\Delta E$. -/
  ΔE : ℝ
  /-- The ideal gas constant $R$. -/
  R : ℝ
  /-- The temperature $T$. -/
  T : ℝ
  /-- The number $m$ of moles of electrons transferred per mole of mediator. -/
  m : ℝ
  /-- Faraday's constant $F$. -/
  F : ℝ
  /-- The total mediator concentration $M_{\mathrm{total}}$. -/
  Mtotal : ℝ
  /-- The anode surface area $A_{\mathrm{sur}}$. -/
  Asur : ℝ
  /-- The reference exchange current density $I_0$. -/
  I₀ : ℝ
  /-- The minimal internal resistance $R_{\min}$. -/
  Rmin : ℝ
  /-- The maximal internal resistance $R_{\max}$. -/
  Rmax : ℝ
  /-- The internal resistance as a function of the total electroactive concentration. -/
  Rint : ℝ → ℝ

variable {ιm ιe : Type*}

/-- **Assumptions on the parameters.** Every numerical parameter of $p$ is positive and
$R_{\min} \le R_{\max}$; the internal resistance $R_{\mathrm{int}}$ is smooth ($C^\infty$),
nonincreasing on $[0, \infty)$, takes values in $[R_{\min}, R_{\max}]$ on $[0, \infty)$, equals
$R_{\max}$ at $0$ (no electroactive bacteria) and tends to $R_{\min}$ as the total electroactive
concentration tends to $\infty$. -/
structure Params.Admissible (p : Params ιm ιe) : Prop where
  D_pos : 0 < p.D
  S₀_pos : 0 < p.S₀
  μmaxM_pos : ∀ j, 0 < p.μmaxM j
  KsM_pos : ∀ j, 0 < p.KsM j
  KdM_pos : ∀ j, 0 < p.KdM j
  yM_pos : ∀ j, 0 < p.yM j
  μmaxE_pos : ∀ j, 0 < p.μmaxE j
  KsE_pos : ∀ j, 0 < p.KsE j
  KmE_pos : ∀ j, 0 < p.KmE j
  KdE_pos : ∀ j, 0 < p.KdE j
  yE_pos : ∀ j, 0 < p.yE j
  γ_pos : 0 < p.γ
  Ymed_pos : 0 < p.Ymed
  ΔE_pos : 0 < p.ΔE
  R_pos : 0 < p.R
  T_pos : 0 < p.T
  m_pos : 0 < p.m
  F_pos : 0 < p.F
  Mtotal_pos : 0 < p.Mtotal
  Asur_pos : 0 < p.Asur
  I₀_pos : 0 < p.I₀
  Rmin_pos : 0 < p.Rmin
  Rmin_le_Rmax : p.Rmin ≤ p.Rmax
  Rint_contDiff : ContDiff ℝ ∞ p.Rint
  Rint_antitoneOn : AntitoneOn p.Rint (Set.Ici 0)
  Rint_mem : ∀ x, 0 ≤ x → p.Rint x ∈ Set.Icc p.Rmin p.Rmax
  Rint_zero : p.Rint 0 = p.Rmax
  Rint_tendsto : Tendsto p.Rint atTop (𝓝 p.Rmin)

/-- **Monod growth rate of a methanogen.** Methanogen $j$ grows at the rate
$\mu_{m,j}(S) = \mu_{\max,m,j} S / (K_{S,m,j} + S)$. -/
noncomputable def methanogenRate (p : Params ιm ιe) (j : ιm) (S : ℝ) : ℝ :=
  mmRate (p.μmaxM j) (p.KsM j) S

/-- **Growth rate of an electroactive species.** Electroactive species $j$, limited by both the
substrate and the oxidized mediator, grows at the rate
$\mu_{e,j}(S, M) = \mu_{\max,e,j} \frac{S}{K_{S,e,j} + S} \frac{M}{K_{M,j} + M}$. -/
noncomputable def electroactiveRate (p : Params ιm ιe) (j : ιe) (S M : ℝ) : ℝ :=
  mmRate (p.μmaxE j) (p.KsE j) S * (M / (p.KmE j + M))

/-- **Break-even concentration of a methanogen.** The substrate concentration
$\lambda_{m,j} = K_{S,m,j} K_{d,m,j} / (\mu_{\max,m,j} - K_{d,m,j})$ at which the growth of
methanogen $j$ balances its decay (a quotient by $0$ is $0$). -/
noncomputable def breakEvenMethanogen (p : Params ιm ιe) (j : ιm) : ℝ :=
  p.KsM j * p.KdM j / (p.μmaxM j - p.KdM j)

/-- **Break-even curve of an electroactive species.** The substrate concentration
$\lambda_{e,j}(M) = K_{S,e,j} K_{d,e,j} / (\mu_{\max,e,j} M / (K_{M,j} + M) - K_{d,e,j})$
at which, at mediator level $M$, the growth of electroactive species $j$ balances its decay (a
quotient by $0$ is $0$). -/
noncomputable def breakEvenElectroactive (p : Params ιm ιe) (j : ιe) (M : ℝ) : ℝ :=
  p.KsE j * p.KdE j / (p.μmaxE j * (M / (p.KmE j + M)) - p.KdE j)

/-- **Mediator level at zero current.**
$M_0 = M_{\mathrm{total}} \bigl(1 - e^{-m F \Delta E / (R T)}\bigr)$, the mediator level at which
the voltage balance holds with current $I = 0$. -/
noncomputable def zeroCurrentMediator (p : Params ιm ιe) : ℝ :=
  p.Mtotal * (1 - exp (-(p.m * p.F * p.ΔE / (p.R * p.T))))

/-- **Voltage balance of the cell.** For electroactive concentrations $X_e$, mediator level $M$
and current $I$, the quantity

$$\Delta E - R_{\mathrm{int}} I -
  \frac{R T}{m F} \Bigl[\ln \frac{M_{\mathrm{total}}}{M_{\mathrm{total}} - M} +
  2 \operatorname{arsinh} \frac{I}{2 A_{\mathrm{sur}} I_0}\Bigr],$$

where $R_{\mathrm{int}}$ is the internal resistance at the total electroactive concentration
$\sum_j X_{e,j}$. The model requires it to vanish. -/
noncomputable def voltageBalance [Fintype ιe] (p : Params ιm ιe) (Xe : ιe → ℝ) (M I : ℝ) : ℝ :=
  p.ΔE - p.Rint (∑ j, Xe j) * I -
    p.R * p.T / (p.m * p.F) *
      (log (p.Mtotal / (p.Mtotal - M)) + 2 * arsinh (I / (2 * p.Asur * p.I₀)))

/-- **Forward solution of the microbial electrolysis cell model.** Functions $S$, $X_m$, $X_e$,
$M$, $I$ of time satisfy, at every $t \ge 0$ with derivatives within $[0, \infty)$,
$S' = D (S_0 - S) - \sum_j \mu_{m,j}(S) X_{m,j}/y_{m,j} - \sum_j \mu_{e,j}(S,M) X_{e,j}/y_{e,j}$,
$X_{m,j}' = (\mu_{m,j}(S) - K_{d,m,j}) X_{m,j}$,
$X_{e,j}' = (\mu_{e,j}(S, M) - K_{d,e,j}) X_{e,j}$,
$M' = \gamma I - Y_M \sum_j \mu_{e,j}(S, M) X_{e,j} / y_{e,j}$, and the voltage balance (it
vanishes at $(X_e(t), M(t), I(t))$). -/
structure IsForwardSolution [Fintype ιm] [Fintype ιe] (p : Params ιm ιe) (S : ℝ → ℝ)
    (Xm : ℝ → ιm → ℝ) (Xe : ℝ → ιe → ℝ) (M I : ℝ → ℝ) : Prop where
  substrate : ∀ t, 0 ≤ t →
    HasDerivWithinAt S
      (p.D * (p.S₀ - S t) - ∑ j, methanogenRate p j (S t) / p.yM j * Xm t j -
        ∑ j, electroactiveRate p j (S t) (M t) / p.yE j * Xe t j) (Set.Ici 0) t
  methanogen : ∀ t, 0 ≤ t → ∀ j,
    HasDerivWithinAt (fun s ↦ Xm s j) ((methanogenRate p j (S t) - p.KdM j) * Xm t j)
      (Set.Ici 0) t
  electroactive : ∀ t, 0 ≤ t → ∀ j,
    HasDerivWithinAt (fun s ↦ Xe s j) ((electroactiveRate p j (S t) (M t) - p.KdE j) * Xe t j)
      (Set.Ici 0) t
  mediator : ∀ t, 0 ≤ t →
    HasDerivWithinAt M
      (p.γ * I t - p.Ymed * ∑ j, electroactiveRate p j (S t) (M t) / p.yE j * Xe t j)
      (Set.Ici 0) t
  balance : ∀ t, 0 ≤ t → voltageBalance p (Xe t) (M t) (I t) = 0

/-- **The initial region.** A state lies in it when $0 < S \le S_0$, every $X_{m,j}$ and every
$X_{e,j}$ is positive, $0 < M \le M_0$ with $M_0$ the mediator level at zero current, and
$0 < I \le \Delta E / R_{\min}$. -/
def InInitialRegion (p : Params ιm ιe) (S : ℝ) (Xm : ιm → ℝ) (Xe : ιe → ℝ) (M I : ℝ) :
    Prop :=
  0 < S ∧ S ≤ p.S₀ ∧ (∀ j, 0 < Xm j) ∧ (∀ j, 0 < Xe j) ∧ 0 < M ∧ M ≤ zeroCurrentMediator p ∧
    0 < I ∧ I ≤ p.ΔE / p.Rmin

/-- **Competitive exclusion by methanogens in the microbial electrolysis cell model.** Let the
parameters of the cell satisfy the source's assumptions: every numerical parameter is positive,
$R_{\min} \le R_{\max}$, and the internal resistance $R_{\mathrm{int}}$ is a smooth function of
the total electroactive concentration, nonincreasing on $[0, \infty)$, with values in
$[R_{\min}, R_{\max}]$, equal to $R_{\max}$ at $0$ and tending to $R_{\min}$ at $\infty$. Let
$(S, X_m, X_e, M, I)$ be a forward solution on $[0, \infty)$, with derivatives within
$[0, \infty)$, of the semi-explicit differential-algebraic system

$$\begin{aligned}
S' &= D (S_0 - S) - \sum_j \frac{\mu_{m,j}(S)}{y_{m,j}} X_{m,j} -
  \sum_j \frac{\mu_{e,j}(S, M)}{y_{e,j}} X_{e,j},\\
X_{m,j}' &= \bigl(\mu_{m,j}(S) - K_{d,m,j}\bigr) X_{m,j}, \qquad
  X_{e,j}' = \bigl(\mu_{e,j}(S, M) - K_{d,e,j}\bigr) X_{e,j},\\
M' &= \gamma I - Y_M \sum_j \frac{\mu_{e,j}(S, M)}{y_{e,j}} X_{e,j},\\
0 &= \Delta E - R_{\mathrm{int}} I -
  \frac{R T}{m F} \Bigl[\ln \frac{M_{\mathrm{total}}}{M_{\mathrm{total}} - M} +
  2 \operatorname{arsinh} \frac{I}{2 A_{\mathrm{sur}} I_0}\Bigr],
\end{aligned}$$

with Monod rates $\mu_{m,j}(S) = \mu_{\max,m,j} \frac{S}{K_{S,m,j} + S}$ and
$\mu_{e,j}(S, M) = \mu_{\max,e,j} \frac{S}{K_{S,e,j} + S} \frac{M}{K_{M,j} + M}$, where
$R_{\mathrm{int}}$ is evaluated at $\sum_j X_{e,j}$. Let the initial state satisfy
$0 < S(0) \le S_0$, $X_{m,j}(0) > 0$ and $X_{e,j}(0) > 0$ for every $j$, $0 < M(0) \le M_0$ and
$0 < I(0) \le \Delta E / R_{\min}$, where
$M_0 = M_{\mathrm{total}} \bigl(1 - e^{-m F \Delta E / (R T)}\bigr)$ is the mediator level solving
the voltage balance at $I = 0$. Write
$\lambda_{m,j} = K_{S,m,j} K_{d,m,j} / (\mu_{\max,m,j} - K_{d,m,j})$ and
$\lambda_{e,j}(M) = K_{S,e,j} K_{d,e,j} / (\mu_{\max,e,j} M / (K_{M,j} + M) - K_{d,e,j})$
for the break-even substrate concentrations (a quotient by $0$ is $0$). Then:

1. A methanogen $j$ with $\lambda_{m,j} \notin (0, S_0]$ dies out: $X_{m,j}(t) \to 0$ as
   $t \to \infty$. An electroactive species $j$ with $\lambda_{e,j}(M) \notin (0, S_0]$ for every
   $M \in (0, M_0]$ dies out: $X_{e,j}(t) \to 0$.
2. Suppose every break-even value is attainable: $\lambda_{m,j} \in (0, S_0]$ for every
   methanogen $j$, and for every electroactive species $j$ some $M \in (0, M_0]$ has
   $\lambda_{e,j}(M) \in (0, S_0]$.
   * If $\lambda_{m,j_1} < \lambda_{m,j}$ for every methanogen $j \ne j_1$ and
     $\lambda_{m,j_1} < \lambda_{e,j}(M_0)$ for every electroactive species $j$, the solution
     converges to the methanogen-only equilibrium: $S(t) \to \lambda_{m,j_1}$,
     $X_{m,j_1}(t) \to D (S_0 - \lambda_{m,j_1}) y_{m,j_1} / \mu_{m,j_1}(\lambda_{m,j_1})$,
     every other $X_{m,j}(t) \to 0$, every $X_{e,j}(t) \to 0$, $M(t) \to M_0$ and $I(t) \to 0$.
   * If the methanogens of a nonempty finite set $K$ share the break-even value
     $\ell = \lambda_{m,j}$ ($j \in K$), $\ell < \lambda_{m,j}$ for every methanogen
     $j \notin K$, and $\ell < \lambda_{e,j}(M_0)$ for every electroactive species $j$, then
     $S(t) \to \ell$, $X_{m,j}(t) \to 0$ for $j \notin K$, every $X_{e,j}(t) \to 0$,
     $M(t) \to M_0$, $I(t) \to 0$, and
     $\sum_{j \in K} \mu_{m,j}(\ell) X_{m,j}(t) / y_{m,j} \to D (S_0 - \ell)$. The source
     states this as approach to the set of states with $S = \ell$, only the methanogens of $K$
     present, $D (S_0 - \ell) = \sum_{j \in K} \mu_{m,j}(\ell) X_{m,j} / y_{m,j}$, $M = M_0$
     and $I = 0$.

The source's condition that $\lambda_{m,j_1}$ be strictly smaller than the other elements of
$\Lambda = \{\lambda_{m,j}\}_j \cup \{\lambda_{e,j}(M_0)\}_j$ is read species by species, as
above, and likewise for the tied value $\ell$. The source assumes that the initial state lies in
a region it calls compact and positively invariant, defined by the inequalities above, the voltage
balance and the boundedness of the dynamics; here the inequalities and the voltage balance at
every $t \ge 0$ are assumed.

Source: H. J. Dudley, Z. J. Ren and D. M. Bortz, "Competitive exclusion in a DAE model for
microbial electrolysis cells", *Mathematical Biosciences and Engineering* 17(5) (2020),
6217–6239, https://doi.org/10.3934/mbe.2020329: system (1.1)–(1.5) and the assumptions on
$R_{\mathrm{int}}$ in Section 1.1, Monod kinetics (4.1)–(4.2), break-even concentrations
(4.3)–(4.4), $M_0$ and $X^*_m$ before Table 2, the region (4.5) and Condition 4.1, Lemma 2,
Condition 4.2, Theorem 2 and Corollary 2.1. -/
theorem_wanted competitive_exclusion_by_methanogens [Fintype ιm] [Fintype ιe]
    (p : Params ιm ιe) (hp : p.Admissible)
    {S : ℝ → ℝ} {Xm : ℝ → ιm → ℝ} {Xe : ℝ → ιe → ℝ} {M I : ℝ → ℝ}
    (hsol : IsForwardSolution p S Xm Xe M I)
    (hinit : InInitialRegion p (S 0) (Xm 0) (Xe 0) (M 0) (I 0)) :
    ((∀ j, breakEvenMethanogen p j ∉ Set.Ioc 0 p.S₀ →
        Tendsto (fun t ↦ Xm t j) atTop (𝓝 0)) ∧
      ∀ j, (∀ M' ∈ Set.Ioc 0 (zeroCurrentMediator p),
          breakEvenElectroactive p j M' ∉ Set.Ioc 0 p.S₀) →
        Tendsto (fun t ↦ Xe t j) atTop (𝓝 0)) ∧
    ((∀ j, breakEvenMethanogen p j ∈ Set.Ioc 0 p.S₀) →
      (∀ j, ∃ M' ∈ Set.Ioc 0 (zeroCurrentMediator p),
        breakEvenElectroactive p j M' ∈ Set.Ioc 0 p.S₀) →
      (∀ j₁, (∀ j, j ≠ j₁ → breakEvenMethanogen p j₁ < breakEvenMethanogen p j) →
        (∀ j, breakEvenMethanogen p j₁ < breakEvenElectroactive p j (zeroCurrentMediator p)) →
        Tendsto S atTop (𝓝 (breakEvenMethanogen p j₁)) ∧
        Tendsto (fun t ↦ Xm t j₁) atTop
          (𝓝 (p.D * (p.S₀ - breakEvenMethanogen p j₁) * p.yM j₁ /
            methanogenRate p j₁ (breakEvenMethanogen p j₁))) ∧
        (∀ j, j ≠ j₁ → Tendsto (fun t ↦ Xm t j) atTop (𝓝 0)) ∧
        (∀ j, Tendsto (fun t ↦ Xe t j) atTop (𝓝 0)) ∧
        Tendsto M atTop (𝓝 (zeroCurrentMediator p)) ∧
        Tendsto I atTop (𝓝 0)) ∧
      ∀ (K : Finset ιm) (ℓ : ℝ), K.Nonempty →
        (∀ j ∈ K, breakEvenMethanogen p j = ℓ) →
        (∀ j ∉ K, ℓ < breakEvenMethanogen p j) →
        (∀ j, ℓ < breakEvenElectroactive p j (zeroCurrentMediator p)) →
        Tendsto S atTop (𝓝 ℓ) ∧
        (∀ j ∉ K, Tendsto (fun t ↦ Xm t j) atTop (𝓝 0)) ∧
        (∀ j, Tendsto (fun t ↦ Xe t j) atTop (𝓝 0)) ∧
        Tendsto M atTop (𝓝 (zeroCurrentMediator p)) ∧
        Tendsto I atTop (𝓝 0) ∧
        Tendsto (fun t ↦ ∑ j ∈ K, methanogenRate p j ℓ * Xm t j / p.yM j) atTop
          (𝓝 (p.D * (p.S₀ - ℓ))))

end WantedExt.Biology.MicrobialElectrolysisCellWanted
