/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.InverseGammaDensity

/-!
# Equilibrium cell densities in the mean-field model of muscular dystrophy

The equilibrium fiber and immune-cell means determine four different scale parameters. For each
population, the corresponding inverse-gamma density has that mean and unit mass and solves the
model's stationary zero-current equation, including the boundary condition at zero.
-/

@[expose] public section

namespace Biology.MuscularDystrophy

open ProbabilityTheory

/-- The four cell populations in the mean-field model: normal fibers, damaged fibers, macrophages,
and cytotoxic T lymphocytes.

Sources: T. Lorenzi, H. Tettamanti and M. Zanella, arXiv:2511.15599, §2. -/
inductive Population where
  /-- Normal muscle fibers (`N`).

Sources: Lorenzi, Tettamanti and Zanella, arXiv:2511.15599, §2. -/
  | normal
  /-- Damaged muscle fibers (`D`).

Sources: Lorenzi, Tettamanti and Zanella, arXiv:2511.15599, §2. -/
  | damaged
  /-- Macrophages (`M`).

Sources: Lorenzi, Tettamanti and Zanella, arXiv:2511.15599, §2. -/
  | macrophage
  /-- Cytotoxic T lymphocytes (`C`).

Sources: Lorenzi, Tettamanti and Zanella, arXiv:2511.15599, §2. -/
  | cytotoxic

open Population

/-- For total fiber mean `s`, rates `β` and recruitment rates `γM, γC`, set
`u = βD βC + βN γC`, `n = βD βC s/u` and `d = βN γC s/u`. The equilibrium means of normal
fibers, damaged fibers, macrophages and T cells are respectively `n`, `d`, `γM d/βM` and
`γC γM d/(βC βM)`. All divisions are real (totalized at zero); the model uses positive rates.

Sources: T. Lorenzi, H. Tettamanti and M. Zanella, arXiv:2511.15599, (18). -/
noncomputable def equilibriumMean (β : Population → ℝ) (γM γC s : ℝ) : Population → ℝ :=
  let u := β damaged * β cytotoxic + β normal * γC
  let d := β normal * γC * s / u
  fun j => match j with
    | normal => β damaged * β cytotoxic * s / u
    | damaged => d
    | macrophage => γM / β macrophage * d
    | cytotoxic => γC * γM / (β cytotoxic * β macrophage) * d

/-- Given rates `β`, noise standard deviations `σ`, recruitment rates `γM, γC` and fiber total
`s`, let `n,d` be the normal and damaged means of (18). The equilibrium scales are
`2βD βC d/(σN² γC)`, `2βN γC n/(σD² βC)`, `2γM d/σM²` and `2γC γM d/(σC² βM)` for
normal fibers, damaged fibers, macrophages and T cells respectively. Divisions are totalized;
model rates and noise intensities are positive.

Sources: T. Lorenzi, H. Tettamanti and M. Zanella, arXiv:2511.15599, (42). -/
noncomputable def equilibriumScale (β σ : Population → ℝ) (γM γC s : ℝ) : Population → ℝ :=
  let m := equilibriumMean β γM γC s
  fun j => match j with
    | normal => 2 * β damaged * β cytotoxic / (σ normal ^ 2 * γC) * m damaged
    | damaged => 2 * β normal * γC / (σ damaged ^ 2 * β cytotoxic) * m normal
    | macrophage => 2 * γM / σ macrophage ^ 2 * m damaged
    | cytotoxic => 2 * γC * γM / (σ cytotoxic ^ 2 * β macrophage) * m damaged

/-- With rates `β`, noise standard deviations `σ`, recruitment rates `γM, γC`, and total fiber
mean `s`, write `ω` for the scale (42) of population `j` and `ν = 1 + 2βⱼ/σⱼ²`. Its profile
at `x > 0` is `ω^ν x^(-ν-1) exp(-ω/x)/Γ(ν)`, extended by zero at `x ≤ 0`. The formula uses
totalized real division; it describes the equilibrium density for positive parameters.

Sources: T. Lorenzi, H. Tettamanti and M. Zanella, arXiv:2511.15599, (41)–(42). -/
noncomputable def equilibriumDensity (β σ : Population → ℝ) (γM γC s : ℝ) (j : Population) :
    ℝ → ℝ :=
  invGammaPDFReal (1 + 2 * β j / σ j ^ 2) (equilibriumScale β σ γM γC s j)

/-- For positive rates `βⱼ`, noise standard deviations `σⱼ`, recruitment rates `γM, γC` and
fiber total `s`, let `mⱼ` be the means (18). The four profiles (41)–(42) are nonnegative, have
unit mass and respective means `mⱼ`. Their currents `(k x - c) f + d (x² f)'` vanish for every
`x ≥ 0`, including the boundary. The triples `(k,c,d)` for `N,D,M,C` are respectively
`(βN mC, βD mM mD, σN² mC/2)`, `(βD mM, βN mN mC, σD² mM/2)`,
`(βM, γM mD, σM²/2)`, and `(βC, γC mM, σC²/2)`.

Sources: T. Lorenzi, H. Tettamanti and M. Zanella, arXiv:2511.15599, (18), (23)–(26),
(31), (41)–(42). -/
theorem equilibriumDensity_stationary {β σ : Population → ℝ} {γM γC s : ℝ}
    (hβ : ∀ j, 0 < β j) (hσ : ∀ j, 0 < σ j) (hM : 0 < γM) (hC : 0 < γC) (hs : 0 < s) :
    let m := equilibriumMean β γM γC s
    let f := equilibriumDensity β σ γM γC s
    IsAffineNoFluxEquilibrium (f normal) (m normal) (β normal * m cytotoxic)
        (β damaged * m macrophage * m damaged) (σ normal ^ 2 * m cytotoxic / 2) ∧
      IsAffineNoFluxEquilibrium (f damaged) (m damaged) (β damaged * m macrophage)
        (β normal * m normal * m cytotoxic) (σ damaged ^ 2 * m macrophage / 2) ∧
      IsAffineNoFluxEquilibrium (f macrophage) (m macrophage) (β macrophage)
        (γM * m damaged) (σ macrophage ^ 2 / 2) ∧
      IsAffineNoFluxEquilibrium (f cytotoxic) (m cytotoxic) (β cytotoxic)
        (γC * m macrophage) (σ cytotoxic ^ 2 / 2) := by
  have bn := hβ normal
  have bd := hβ damaged
  have bm := hβ macrophage
  have bc := hβ cytotoxic
  have sn := hσ normal
  have sd := hσ damaged
  have sm := hσ macrophage
  have sc := hσ cytotoxic
  have hu : 0 < β damaged * β cytotoxic + β normal * γC := by positivity
  have profile (j : Population) (m k c d : ℝ) (hb : 0 < equilibriumScale β σ γM γC s j)
      (hm : equilibriumScale β σ γM γC s j = 2 * β j / σ j ^ 2 * m)
      (hk : k = d * (2 * β j / σ j ^ 2)) (hc : c = d * equilibriumScale β σ γM γC s j) :
      IsAffineNoFluxEquilibrium (equilibriumDensity β σ γM γC s j) m k c d := by
    have hq : 0 < 2 * β j / σ j ^ 2 := div_pos (mul_pos two_pos (hβ j)) (sq_pos_of_pos (hσ j))
    have h := isAffineNoFluxEquilibrium_invGammaPDFReal (by linarith : 1 < 1 + 2 * β j / σ j ^ 2)
      hb d
    simpa only [add_sub_cancel_left, ← hk, ← hc, (div_eq_iff hq.ne').mpr (hm.trans (mul_comm _ _))]
      using h
  dsimp only
  refine ⟨profile normal _ _ _ _ ?_ ?_ ?_ ?_, profile damaged _ _ _ _ ?_ ?_ ?_ ?_,
    profile macrophage _ _ _ _ ?_ ?_ ?_ ?_, profile cytotoxic _ _ _ _ ?_ ?_ ?_ ?_⟩
  all_goals dsimp [equilibriumScale, equilibriumMean]
  all_goals first | positivity | field_simp [ne_of_gt bn, ne_of_gt bd, ne_of_gt bm, ne_of_gt bc,
    ne_of_gt sn, ne_of_gt sd, ne_of_gt sm, ne_of_gt sc, ne_of_gt hC, ne_of_gt hu] <;> ring

end Biology.MuscularDystrophy
