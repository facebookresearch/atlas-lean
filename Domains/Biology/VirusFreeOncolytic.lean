/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Virus-free equilibria of the oncolytic virotherapy model

The oncolytic virotherapy model tracks uninfected and infected normal cells (`NS`,
`NI`), uninfected and infected tumour cells (`TS`, `TI`), free virus (`V`), and
tumour-specific and virus-specific immune cells (`YT`, `YV`). This module defines
the model parameters `Parameters` with the positivity predicate `Admissible`, the
state space `State` with the `zeroState`, the virus-free predicate `IsVirusFree`
and the constant-equilibrium predicate `IsConstantEquilibrium`, and proves
`isNonzeroVirusFreeEquilibrium_iff`: with admissible parameters, the nonzero
virus-free constant equilibria with `NS`, `TS`, `YT ≥ 0` are exactly the normal-only
state `E_N = (KN, 0, 0, 0, 0, 0, 0)`, the tumour-only state
`E_T = (0, 0, T₀, 0, 0, Y₀, 0)` and the coexistence state
`E_NT = (KN, 0, T₀, 0, 0, Y₀, 0)`, where `T₀` is `tumourCellEquilibrium p`, the
positive root of the tumour quadratic, and `Y₀` is `tumourImmuneEquilibrium p`,
the immune level it induces.

Sources: K. J. Mahasa, A. Eladdadi, L. de Pillis and R. Ouifki,
"Oncolytic potency and reduced virus tumor-specificity in oncolytic virotherapy.
A mathematical modelling approach", PLoS ONE 12 (2017), e0184347,
model Equations (1)–(7) and virus-free steady states (8)–(10),
https://doi.org/10.1371/journal.pone.0184347.
-/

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

private def quadXi (p : Parameters) : ℝ := p.h * p.deltaT + p.pT

private def quadA (p : Parameters) : ℝ := p.rT * quadXi p

private def quadB (p : Parameters) : ℝ :=
  (p.gammaT - p.rT) * p.KT * quadXi p +
    (p.h * p.rT - p.KT * p.gammaT) * p.h * p.deltaT

private def quadC (p : Parameters) : ℝ := -p.KT * p.deltaT * p.h ^ 2 * p.rT

private def quadDisc (p : Parameters) : ℝ := (quadB p) ^ 2 - 4 * quadA p * quadC p

private theorem adm_core (p : Parameters) (hp : Admissible p) :
    0 < p.rN ∧ 0 < p.rT ∧ 0 < p.KN ∧ 0 < p.KT ∧ 0 < p.gammaT ∧ 0 < p.pT ∧
      0 < p.deltaT ∧ 0 < p.h := by
  obtain ⟨hrN, hrT, hKN, hKT, -, -, -, -, hgamT, -, -, -, -, hpT, -, hdelT, -,
    hh, -⟩ := hp
  exact ⟨hrN, hrT, hKN, hKT, hgamT, hpT, hdelT, hh⟩

private theorem T0_eq (p : Parameters) :
    tumourCellEquilibrium p =
      (-quadB p + Real.sqrt (quadDisc p)) / (2 * quadA p) := rfl

private theorem Y0_eq (p : Parameters) :
    tumourImmuneEquilibrium p =
      p.pT * tumourCellEquilibrium p /
        (p.deltaT * (tumourCellEquilibrium p + p.h)) := rfl

private theorem quadXi_pos (p : Parameters) (hp : Admissible p) : 0 < quadXi p := by
  obtain ⟨-, -, -, -, -, hpT, hdelT, hh⟩ := adm_core p hp
  have h1 : 0 < p.h * p.deltaT := mul_pos hh hdelT
  simp only [quadXi]
  linarith

private theorem quadA_pos (p : Parameters) (hp : Admissible p) : 0 < quadA p := by
  obtain ⟨-, hrT, -, -, -, -, -, -⟩ := adm_core p hp
  have hxi := quadXi_pos p hp
  simp only [quadA]
  exact mul_pos hrT hxi

private theorem quadC_neg (p : Parameters) (hp : Admissible p) : quadC p < 0 := by
  obtain ⟨-, hrT, -, hKT, -, -, hdelT, hh⟩ := adm_core p hp
  have hpos : 0 < p.KT * p.deltaT * (p.h * p.h) * p.rT :=
    mul_pos (mul_pos (mul_pos hKT hdelT) (mul_pos hh hh)) hrT
  have hsq : p.h ^ 2 = p.h * p.h := pow_two _
  simp only [quadC, hsq]
  linarith

private theorem quadDisc_pos (p : Parameters) (hp : Admissible p) :
    0 < quadDisc p := by
  have ha := quadA_pos p hp
  have hc := quadC_neg p hp
  have hsq : 0 ≤ (quadB p) ^ 2 := sq_nonneg _
  have hmul : quadA p * quadC p < 0 := mul_neg_of_pos_of_neg ha hc
  simp only [quadDisc]
  linarith

private theorem sqrt_disc_pos (p : Parameters) (hp : Admissible p) :
    0 < Real.sqrt (quadDisc p) :=
  Real.sqrt_pos.mpr (quadDisc_pos p hp)

private theorem sqrt_disc_sq (p : Parameters) (hp : Admissible p) :
    Real.sqrt (quadDisc p) * Real.sqrt (quadDisc p) = quadDisc p :=
  Real.mul_self_sqrt (le_of_lt (quadDisc_pos p hp))

private theorem discrim_sqrt (p : Parameters) (hp : Admissible p) :
    discrim (quadA p) (quadB p) (quadC p) =
      Real.sqrt (quadDisc p) * Real.sqrt (quadDisc p) := by
  have h := sqrt_disc_sq p hp
  simpa only [discrim, quadDisc] using h.symm

private theorem abs_b_lt_s (a b c s : ℝ) (ha : 0 < a) (hc : c < 0)
    (hs : s * s = b ^ 2 - 4 * a * c) (hspos : 0 < s) : |b| < s := by
  have hac : a * c < 0 := mul_neg_of_pos_of_neg ha hc
  have hsq : b ^ 2 < s ^ 2 := by
    have h : b ^ 2 < s * s := by linarith
    simpa only [pow_two] using h
  exact abs_lt_of_sq_lt_sq hsq hspos.le

private theorem T0_pos (p : Parameters) (hp : Admissible p) :
    0 < tumourCellEquilibrium p := by
  have ha := quadA_pos p hp
  have hc := quadC_neg p hp
  have hspos := sqrt_disc_pos p hp
  have hs : Real.sqrt (quadDisc p) * Real.sqrt (quadDisc p) =
      (quadB p) ^ 2 - 4 * quadA p * quadC p := by
    simpa only [quadDisc] using sqrt_disc_sq p hp
  have habs := abs_b_lt_s (quadA p) (quadB p) (quadC p)
    (Real.sqrt (quadDisc p)) ha hc hs hspos
  have hb : quadB p < Real.sqrt (quadDisc p) := (abs_lt.mp habs).2
  rw [T0_eq]
  exact div_pos (by linarith) (by linarith)

private theorem T1_neg (p : Parameters) (hp : Admissible p) :
    (-quadB p - Real.sqrt (quadDisc p)) / (2 * quadA p) < 0 := by
  have ha := quadA_pos p hp
  have hc := quadC_neg p hp
  have hspos := sqrt_disc_pos p hp
  have hs : Real.sqrt (quadDisc p) * Real.sqrt (quadDisc p) =
      (quadB p) ^ 2 - 4 * quadA p * quadC p := by
    simpa only [quadDisc] using sqrt_disc_sq p hp
  have habs := abs_b_lt_s (quadA p) (quadB p) (quadC p)
    (Real.sqrt (quadDisc p)) ha hc hs hspos
  have hnb : -Real.sqrt (quadDisc p) < quadB p := (abs_lt.mp habs).1
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

private theorem T0_add_h_pos (p : Parameters) (hp : Admissible p) :
    0 < tumourCellEquilibrium p + p.h := by
  have hT := T0_pos p hp
  obtain ⟨-, -, -, -, -, -, -, hh⟩ := adm_core p hp
  linarith

private theorem Y0_pos (p : Parameters) (hp : Admissible p) :
    0 < tumourImmuneEquilibrium p := by
  rw [Y0_eq]
  obtain ⟨-, -, -, -, -, hpT, hdelT, -⟩ := adm_core p hp
  have hT := T0_pos p hp
  have hTh := T0_add_h_pos p hp
  exact div_pos (mul_pos hpT hT) (mul_pos hdelT hTh)

private theorem quad_root_T0 (p : Parameters) (hp : Admissible p) :
    quadA p * (tumourCellEquilibrium p * tumourCellEquilibrium p) +
      quadB p * tumourCellEquilibrium p + quadC p = 0 := by
  have ha : quadA p ≠ 0 := ne_of_gt (quadA_pos p hp)
  have hds := discrim_sqrt p hp
  have hT := T0_eq p
  exact (quadratic_eq_zero_iff ha hds _).mpr (Or.inl hT)

private theorem h6poly (p : Parameters) (hp : Admissible p) (x y : ℝ)
    (hx : 0 ≤ x)
    (h6 : p.pT * (x / (p.h + x)) - p.deltaT * y = 0) :
    p.pT * x = p.deltaT * y * (p.h + x) := by
  obtain ⟨-, -, -, -, -, -, -, hh⟩ := adm_core p hp
  have hD : p.h + x ≠ 0 := ne_of_gt (by linarith)
  have h6e : p.pT * (x / (p.h + x)) = p.deltaT * y := by linarith
  field_simp at h6e
  linear_combination h6e

private theorem D3_pos (p : Parameters) (hp : Admissible p) (x : ℝ)
    (hx : 0 ≤ x) : 0 < x * quadXi p + p.h ^ 2 * p.deltaT := by
  obtain ⟨-, -, -, -, -, -, hdelT, hh⟩ := adm_core p hp
  have hxi := quadXi_pos p hp
  have hx_xi : 0 ≤ x * quadXi p := mul_nonneg hx (le_of_lt hxi)
  have hh2 : 0 < p.h ^ 2 := by
    have h := mul_pos hh hh
    simpa only [pow_two] using h
  have hh2d : 0 < p.h ^ 2 * p.deltaT := mul_pos hh2 hdelT
  linarith

private theorem frac_eq (p : Parameters) (hp : Admissible p) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h6 : p.pT * (x / (p.h + x)) - p.deltaT * y = 0) :
    y / (p.h + y) = p.pT * x / (x * quadXi p + p.h ^ 2 * p.deltaT) := by
  obtain ⟨-, -, -, -, -, -, -, hh⟩ := adm_core p hp
  have hDy : p.h + y ≠ 0 := ne_of_gt (by linarith)
  have hD3 := D3_pos p hp x hx
  have h6' := h6poly p hp x y hx h6
  rw [div_eq_div_iff hDy (ne_of_gt hD3)]
  simp only [quadXi]
  linear_combination -p.h * h6'

private theorem y_eq_of (p : Parameters) (hp : Admissible p) (x y : ℝ)
    (hx : 0 ≤ x)
    (h6 : p.pT * (x / (p.h + x)) - p.deltaT * y = 0) :
    y = p.pT * x / (p.deltaT * (p.h + x)) := by
  obtain ⟨-, -, -, -, -, -, hdelT, hh⟩ := adm_core p hp
  have hD : p.h + x ≠ 0 := ne_of_gt (by linarith)
  have hdel : p.deltaT ≠ 0 := ne_of_gt hdelT
  have hden : p.deltaT * (p.h + x) ≠ 0 := mul_ne_zero hdel hD
  have h6' := h6poly p hp x y hx h6
  rw [eq_div_iff hden]
  linear_combination -h6'

private theorem model2quad (p : Parameters) (hp : Admissible p) (x : ℝ)
    (hD3 : x * quadXi p + p.h ^ 2 * p.deltaT ≠ 0)
    (hmodel : p.rT * (1 - x / p.KT) -
      p.gammaT * (p.pT * x / (x * quadXi p + p.h ^ 2 * p.deltaT)) = 0) :
    quadA p * (x * x) + quadB p * x + quadC p = 0 := by
  obtain ⟨-, -, -, hKT, -, -, -, -⟩ := adm_core p hp
  have hKTe : p.KT ≠ 0 := ne_of_gt hKT
  field_simp at hmodel
  simp only [quadA, quadB, quadC, quadXi] at hmodel ⊢
  linear_combination -hmodel

private theorem quad2model (p : Parameters) (hp : Admissible p) (x : ℝ)
    (hD3 : x * quadXi p + p.h ^ 2 * p.deltaT ≠ 0)
    (hquad : quadA p * (x * x) + quadB p * x + quadC p = 0) :
    p.rT * (1 - x / p.KT) -
      p.gammaT * (p.pT * x / (x * quadXi p + p.h ^ 2 * p.deltaT)) = 0 := by
  obtain ⟨-, -, -, hKT, -, -, -, -⟩ := adm_core p hp
  have hKTe : p.KT ≠ 0 := ne_of_gt hKT
  have hquad' := hquad
  simp only [quadA, quadB, quadC, quadXi] at hquad'
  field_simp
  simp only [quadXi]
  linear_combination -hquad'

private theorem Y0_eq6 (p : Parameters) (hp : Admissible p) :
    p.pT * (tumourCellEquilibrium p / (p.h + tumourCellEquilibrium p)) -
      p.deltaT * tumourImmuneEquilibrium p = 0 := by
  obtain ⟨-, -, -, -, -, -, hdelT, hh⟩ := adm_core p hp
  have hT := T0_pos p hp
  have hD1 : p.h + tumourCellEquilibrium p ≠ 0 := ne_of_gt (by linarith)
  have hD2 : tumourCellEquilibrium p + p.h ≠ 0 := ne_of_gt (by linarith)
  have hdel : p.deltaT ≠ 0 := ne_of_gt hdelT
  have hDEN : p.deltaT * (tumourCellEquilibrium p + p.h) ≠ 0 :=
    mul_ne_zero hdel hD2
  rw [Y0_eq]
  field_simp
  ring

private theorem T0_reduced (p : Parameters) (hp : Admissible p) :
    p.rT * (1 - tumourCellEquilibrium p / p.KT) -
      p.gammaT * (tumourImmuneEquilibrium p /
        (p.h + tumourImmuneEquilibrium p)) = 0 := by
  have hT := T0_pos p hp
  have hY := Y0_pos p hp
  have hfr := frac_eq p hp (tumourCellEquilibrium p) (tumourImmuneEquilibrium p)
    (le_of_lt hT) (le_of_lt hY) (Y0_eq6 p hp)
  rw [hfr]
  have hD3 : tumourCellEquilibrium p * quadXi p + p.h ^ 2 * p.deltaT ≠ 0 :=
    ne_of_gt (D3_pos p hp _ (le_of_lt hT))
  exact quad2model p hp (tumourCellEquilibrium p) hD3 (quad_root_T0 p hp)

private theorem tumour_unique (p : Parameters) (hp : Admissible p) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h6 : p.pT * (x / (p.h + x)) - p.deltaT * y = 0)
    (h2 : x = 0 ∨
      p.rT * (1 - x / p.KT) - p.gammaT * (y / (p.h + y)) = 0) :
    (x = 0 ∧ y = 0) ∨
      (x = tumourCellEquilibrium p ∧ y = tumourImmuneEquilibrium p) := by
  obtain ⟨-, -, -, -, -, -, hdelT, -⟩ := adm_core p hp
  rcases h2 with rfl | hinner
  · have h6x : p.pT * ((0 : ℝ) / (p.h + 0)) = p.deltaT * y := by linarith
    simp only [zero_div, mul_zero] at h6x
    have hdy : p.deltaT * y = 0 := h6x.symm
    have hy0 : y = 0 := (mul_eq_zero.mp hdy).resolve_left (ne_of_gt hdelT)
    exact Or.inl ⟨rfl, hy0⟩
  · have hfr := frac_eq p hp x y hx hy h6
    rw [hfr] at hinner
    have hD3 : x * quadXi p + p.h ^ 2 * p.deltaT ≠ 0 :=
      ne_of_gt (D3_pos p hp x hx)
    have hroot := model2quad p hp x hD3 hinner
    have ha : quadA p ≠ 0 := ne_of_gt (quadA_pos p hp)
    have hds := discrim_sqrt p hp
    have hroots := (quadratic_eq_zero_iff ha hds x).mp hroot
    rcases hroots with hxT | hxT1
    · have hx0 : x = tumourCellEquilibrium p := hxT.trans (T0_eq p).symm
      have hy_eq := y_eq_of p hp x y hx h6
      rw [hx0] at hy_eq
      have hY0 := Y0_eq p
      have hcomm : p.h + tumourCellEquilibrium p =
          tumourCellEquilibrium p + p.h := add_comm _ _
      rw [hcomm] at hy_eq
      exact Or.inr ⟨hx0, hy_eq.trans hY0.symm⟩
    · exfalso
      have hT1 := T1_neg p hp
      rw [← hxT1] at hT1
      linarith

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
public theorem isNonzeroVirusFreeEquilibrium_iff (p : Parameters) (s : State)
    (hp : Admissible p) :
    let T₀ := tumourCellEquilibrium p
    let Y₀ := tumourImmuneEquilibrium p
    (0 ≤ s.NS ∧ 0 ≤ s.TS ∧ 0 ≤ s.YT ∧ IsVirusFree s ∧
      IsConstantEquilibrium p s ∧ s ≠ zeroState) ↔
      s = ⟨p.KN, 0, 0, 0, 0, 0, 0⟩ ∨
      s = ⟨0, 0, T₀, 0, 0, Y₀, 0⟩ ∨
      s = ⟨p.KN, 0, T₀, 0, 0, Y₀, 0⟩ := by
  dsimp only
  obtain ⟨hrN, -, hKN, -, -, -, -, -⟩ := adm_core p hp
  constructor
  · rintro ⟨_hNS, hTS, hYT, hvf, heq, hne⟩
    obtain ⟨hNI, hTI, hV, hYV⟩ := hvf
    obtain ⟨h1, h2, -, -, -, h6, -⟩ := heq
    have h1e : p.rN * s.NS * (1 - s.NS / p.KN) = 0 := by
      simpa only [hNI, hV, add_zero, mul_zero, sub_zero] using h1
    have h1a : p.rN * (s.NS * (1 - s.NS / p.KN)) = 0 := by
      linear_combination h1e
    have hNS0 : s.NS * (1 - s.NS / p.KN) = 0 :=
      (mul_eq_zero.mp h1a).resolve_left (ne_of_gt hrN)
    have hNS_cases : s.NS = 0 ∨ s.NS = p.KN := by
      rcases mul_eq_zero.mp hNS0 with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        have hKNe : p.KN ≠ 0 := ne_of_gt hKN
        have hdiv : s.NS / p.KN = 1 := by linarith
        have hmul : s.NS = 1 * p.KN := (div_eq_iff hKNe).mp hdiv
        linarith
    have h2e : p.rT * s.TS * (1 - s.TS / p.KT) -
        p.gammaT * (s.YT / (p.h + s.YT)) * s.TS = 0 := by
      simpa only [hTI, hV, add_zero, mul_zero, sub_zero] using h2
    have h2s : s.TS * (p.rT * (1 - s.TS / p.KT) -
        p.gammaT * (s.YT / (p.h + s.YT))) = 0 := by
      linear_combination h2e
    have h6e : p.pT * (s.TS / (p.h + s.TS)) - p.deltaT * s.YT = 0 := by
      simpa only [hTI, add_zero] using h6
    have h2cases : s.TS = 0 ∨
        p.rT * (1 - s.TS / p.KT) - p.gammaT * (s.YT / (p.h + s.YT)) = 0 :=
      mul_eq_zero.mp h2s
    have htum := tumour_unique p hp s.TS s.YT hTS hYT h6e h2cases
    rcases hNS_cases with hNS0' | hNSK
    · rcases htum with ⟨hts0, hyt0⟩ | ⟨htsT, hytY⟩
      · exfalso
        apply hne
        cases s with | mk ns ni ts ti v yt yv =>
          simp only [State.mk.injEq, zeroState]
          exact ⟨by simpa using hNS0', by simpa using hNI, by simpa using hts0,
            by simpa using hTI, by simpa using hV, by simpa using hyt0,
            by simpa using hYV⟩
      · refine Or.inr (Or.inl ?_)
        cases s with | mk ns ni ts ti v yt yv =>
          simp only [State.mk.injEq]
          exact ⟨by simpa using hNS0', by simpa using hNI, by simpa using htsT,
            by simpa using hTI, by simpa using hV, by simpa using hytY,
            by simpa using hYV⟩
    · rcases htum with ⟨hts0, hyt0⟩ | ⟨htsT, hytY⟩
      · refine Or.inl ?_
        cases s with | mk ns ni ts ti v yt yv =>
          simp only [State.mk.injEq]
          exact ⟨by simpa using hNSK, by simpa using hNI, by simpa using hts0,
            by simpa using hTI, by simpa using hV, by simpa using hyt0,
            by simpa using hYV⟩
      · refine Or.inr (Or.inr ?_)
        cases s with | mk ns ni ts ti v yt yv =>
          simp only [State.mk.injEq]
          exact ⟨by simpa using hNSK, by simpa using hNI, by simpa using htsT,
            by simpa using hTI, by simpa using hV, by simpa using hytY,
            by simpa using hYV⟩
  · rintro (rfl | rfl | rfl)
    · have hKNe : p.KN ≠ 0 := ne_of_gt hKN
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hKN.le
      · exact le_refl _
      · exact le_refl _
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [add_zero, div_self hKNe, sub_self, mul_zero]
        · simp only [add_zero, zero_div, mul_zero, zero_mul, sub_zero]
        · simp only [mul_zero, sub_zero]
        · simp only [add_zero, zero_div, mul_zero, sub_zero]
        · simp only [add_zero, mul_zero, sub_zero]
        · simp only [add_zero, zero_div, mul_zero, sub_zero]
        · simp only [add_zero, mul_zero, sub_zero]
      · intro hcon
        have hNS : p.KN = 0 := by
          simpa only [zeroState] using congrArg State.NS hcon
        exact hKN.ne' hNS
    · have hT := T0_pos p hp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact le_refl _
      · exact hT.le
      · exact (Y0_pos p hp).le
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [add_zero, zero_div, mul_zero, zero_mul, sub_zero]
        · dsimp only
          linear_combination tumourCellEquilibrium p * (T0_reduced p hp)
        · simp only [mul_zero, sub_zero]
        · simp only [mul_zero, sub_zero]
        · simp only [add_zero, mul_zero, sub_zero]
        · simpa only [add_zero] using Y0_eq6 p hp
        · simp only [add_zero, mul_zero, sub_zero]
      · intro hcon
        have hTS : tumourCellEquilibrium p = 0 := by
          simpa only [zeroState] using congrArg State.TS hcon
        exact hT.ne' hTS
    · have hT := T0_pos p hp
      have hKNe : p.KN ≠ 0 := ne_of_gt hKN
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hKN.le
      · exact hT.le
      · exact (Y0_pos p hp).le
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [add_zero, div_self hKNe, sub_self, mul_zero]
        · dsimp only
          linear_combination tumourCellEquilibrium p * (T0_reduced p hp)
        · simp only [mul_zero, sub_zero]
        · simp only [mul_zero, sub_zero]
        · simp only [add_zero, mul_zero, sub_zero]
        · simpa only [add_zero] using Y0_eq6 p hp
        · simp only [add_zero, mul_zero, sub_zero]
      · intro hcon
        have hNS : p.KN = 0 := by
          simpa only [zeroState] using congrArg State.NS hcon
        exact hKN.ne' hNS

end WantedExt.Biology.VirusFreeOncolyticWanted
