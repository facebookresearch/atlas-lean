/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt

/-! # Virus-free equilibria of the oncolytic virotherapy model -/

@[expose] public section

namespace WantedExt.Biology.VirusFreeOncolyticWanted

structure Parameters where
  rN : ℝ
  rT : ℝ
  KN : ℝ
  KT : ℝ
  betaN : ℝ
  betaT : ℝ
  lambdaN : ℝ
  lambdaT : ℝ
  gammaT : ℝ
  gammaV : ℝ
  bN : ℝ
  bT : ℝ
  omega : ℝ
  pT : ℝ
  pV : ℝ
  deltaT : ℝ
  deltaV : ℝ
  h : ℝ
  tau : ℝ

def Admissible (p : Parameters) : Prop :=
  0 < p.rN ∧ 0 < p.rT ∧ 0 < p.KN ∧ 0 < p.KT ∧
    0 < p.betaN ∧ 0 < p.betaT ∧ 0 < p.lambdaN ∧ 0 < p.lambdaT ∧
    0 < p.gammaT ∧ 0 < p.gammaV ∧ 0 < p.bN ∧ 0 < p.bT ∧
    0 < p.omega ∧ 0 < p.pT ∧ 0 < p.pV ∧ 0 < p.deltaT ∧
    0 < p.deltaV ∧ 0 < p.h ∧ 0 ≤ p.tau

/-- Normal cells, tumour cells, free virus, and tumour-specific and virus-specific immune cells;
`NS`, `TS` are uninfected and `NI`, `TI` are infected. -/
structure State where
  NS : ℝ
  NI : ℝ
  TS : ℝ
  TI : ℝ
  V : ℝ
  YT : ℝ
  YV : ℝ

def zeroState : State := ⟨0, 0, 0, 0, 0, 0, 0⟩

def IsVirusFree (s : State) : Prop :=
  s.NI = 0 ∧ s.TI = 0 ∧ s.V = 0 ∧ s.YV = 0

/-- The state is a constant equilibrium of the model with parameters `p`:
$r_N N_S (1 - (N_S + N_I) / K_N) - \beta_N N_S V = 0$,
$r_T T_S (1 - (T_S + T_I) / K_T) - \beta_T T_S V -
\gamma_T \frac{Y_T}{h + Y_T} T_S = 0$,
$\beta_N N_S V - \lambda_N N_I - \gamma_V Y_V N_I = 0$,
$\beta_T T_S V - \lambda_T T_I -
\gamma_T \frac{Y_T}{h + Y_T} T_I - \gamma_V Y_V T_I = 0$,
$b_T \lambda_T T_I + b_N \lambda_N N_I - \omega V = 0$,
$p_T \frac{T_S + T_I}{h + T_S + T_I} - \delta_T Y_T = 0$ and
$p_V (T_I + N_I) - \delta_V Y_V = 0$:
the right-hand sides of Mahasa et al. (2017), Eqs (1)–(7), at a constant state,
where the delayed values $T_I (t - \tau)$, $N_I (t - \tau)$ equal the current ones.
Logistic growth competes in the totals $N_S + N_I$ and $T_S + T_I$; tumour killing uses
the Michaelis–Menten factor $Y_T / (h + Y_T)$; tumour immune stimulation uses
$(T_S + T_I) / (h + T_S + T_I)$; the same constant $h$ is both half-saturation constant.

Source: K. J. Mahasa, A. Eladdadi, L. de Pillis and R. Ouifki,
"Oncolytic potency and reduced virus tumor-specificity in oncolytic virotherapy.
A mathematical modelling approach", PLoS ONE 12 (2017), e0184347, Eqs (1)–(7),
https://doi.org/10.1371/journal.pone.0184347. -/
def IsConstantEquilibrium (p : Parameters) (s : State) : Prop :=
  p.rN * s.NS * (1 - (s.NS + s.NI) / p.KN) - p.betaN * s.NS * s.V = 0 ∧
    p.rT * s.TS * (1 - (s.TS + s.TI) / p.KT) - p.betaT * s.TS * s.V -
      p.gammaT * (s.YT / (p.h + s.YT)) * s.TS = 0 ∧
    p.betaN * s.NS * s.V - p.lambdaN * s.NI - p.gammaV * s.YV * s.NI = 0 ∧
    p.betaT * s.TS * s.V - p.lambdaT * s.TI -
      p.gammaT * (s.YT / (p.h + s.YT)) * s.TI - p.gammaV * s.YV * s.TI = 0 ∧
    p.bT * p.lambdaT * s.TI + p.bN * p.lambdaN * s.NI - p.omega * s.V = 0 ∧
    p.pT * ((s.TS + s.TI) / (p.h + s.TS + s.TI)) - p.deltaT * s.YT = 0 ∧
    p.pV * (s.TI + s.NI) - p.deltaV * s.YV = 0

noncomputable def tumourCellEquilibrium (p : Parameters) : ℝ :=
  let xi := p.h * p.deltaT + p.pT
  let a := p.rT * xi
  let b := (p.gammaT - p.rT) * p.KT * xi +
    (p.h * p.rT - p.KT * p.gammaT) * p.h * p.deltaT
  let c := -p.KT * p.deltaT * p.h ^ 2 * p.rT
  (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)

noncomputable def tumourImmuneEquilibrium (p : Parameters) : ℝ :=
  p.pT * tumourCellEquilibrium p / (p.deltaT * (tumourCellEquilibrium p + p.h))

/-- With positive model parameters and nonnegative antiviral-response delay, the nonzero
virus-free constant equilibria with `NS`, `TS`, `YT ≥ 0` are exactly the normal-only state
`E_N`, the tumour-only state `E_T`, and the coexistence state `E_NT`. Their tumour and immune
coordinates are `tumourCellEquilibrium p` and `tumourImmuneEquilibrium p`, respectively.
The zero equilibrium is excluded. Real division and square root are totalized in the
definitions; no additional discriminant or root-positivity hypothesis is imposed.

Source: K. J. Mahasa, A. Eladdadi, L. de Pillis and R. Ouifki,
"Oncolytic potency and reduced virus tumor-specificity in oncolytic virotherapy.
A mathematical modelling approach", PLoS ONE 12 (2017), e0184347,
model Equations (1)–(7) and virus-free steady states (8)–(10),
https://doi.org/10.1371/journal.pone.0184347. -/
public theorem_wanted isNonzeroVirusFreeEquilibrium_iff (p : Parameters) (s : State)
    (hp : Admissible p) :
    let T₀ := tumourCellEquilibrium p
    let Y₀ := tumourImmuneEquilibrium p
    (0 ≤ s.NS ∧ 0 ≤ s.TS ∧ 0 ≤ s.YT ∧ IsVirusFree s ∧
      IsConstantEquilibrium p s ∧ s ≠ zeroState) ↔
      s = ⟨p.KN, 0, 0, 0, 0, 0, 0⟩ ∨
      s = ⟨0, 0, T₀, 0, 0, Y₀, 0⟩ ∨
      s = ⟨p.KN, 0, T₀, 0, 0, Y₀, 0⟩

end WantedExt.Biology.VirusFreeOncolyticWanted
