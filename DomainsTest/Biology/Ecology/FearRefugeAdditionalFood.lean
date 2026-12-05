/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FearRefugeAdditionalFood

/-! Tests for the predator–prey model with fear, prey refuge and additional food, at the
source's Table 1 parameters (where `ū = 19` and `s = 11/20`) and at two variants, one with a small
conversion coefficient `c = 1/10` and one with `A = 275`: the standing assumptions hold, `E₀` is
unstable, `E₁` is unstable at Table 1 but locally exponentially stable with `c = 1/10`, no
prey-free equilibrium exists at Table 1 since `μ₁ s = 11/200` exceeds `c a η A = 81/2500`, and
with `A = 275` the prey-free state is `E₂ = (0, 10)`, which is locally exponentially stable. -/

@[expose] public section

namespace DomainsTest.Biology.Ecology.FearRefugeAdditionalFood

open Domains.Biology.Ecology.FearRefugeAdditionalFood MathlibExt.Analysis.ODE

/-- **Table 1 parameters.** `r = 1`, `ω = 10`, `a = 0.36`, `m = 0.42`, `b = 0.5`, `α = 0.5`,
`η = 0.05`, `A = 2`, `d = 0.05`, `p = 0.05`, `c = 0.9`, `l = 0.005`, `μ₁ = 0.1`, `μ₂ = 0.05`.

Source: S. Saha, S. Pal and R. Melnik, arXiv:2310.01392v3, Table 1. -/
noncomputable def table1 : Params :=
  { r := 1, d := 0.05, p := 0.05, a := 0.36, m := 0.42, b := 0.5, α := 0.5, η := 0.05, A := 2,
    c := 0.9, μ₁ := 0.1, μ₂ := 0.05, ω := 10, l := 0.005 }

private theorem table1_admissible : table1.Admissible := by
  constructor <;> norm_num [table1]

private theorem table1_uBar : table1.uBar = 19 := by norm_num [Params.uBar, table1]

private theorem table1_s : table1.s = 11 / 20 := by norm_num [Params.s, table1]

example : ¬ IsLyapunovStable table1.field Params.e₀ :=
  Params.not_isLyapunovStable_e₀ table1_admissible

-- At Table 1 the predator invades the predator-free state: `μ₁ s - c a η A = 0.0226` is less
-- than `(c a - μ₁) (1 - m) ū = 2.46848`, and `a = 0.36` exceeds `a_TC₁`.
example : ¬ IsLyapunovStable table1.field table1.e₁ :=
  (Params.e₁_stability table1_admissible).2.1 (by
    rw [table1_uBar, table1_s]
    norm_num [table1])

example : table1.aTC₁ < table1.a := by
  have h := (Params.e₁_stability table1_admissible).2.2.1
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with hlt | heq
  · have := h.1 hlt
    rw [table1_uBar, table1_s] at this
    norm_num [table1] at this
  · rw [Params.aTC₁, table1_uBar, table1_s] at heq
    norm_num [table1] at heq

-- No prey-free equilibrium at Table 1: `μ₁ s = 0.055` is not below `c a η A = 0.0324`.
example : ¬ ∃ v, 0 < v ∧ table1.field ![0, v] = 0 := by
  rw [(Params.preyFree table1_admissible).1, table1_s]
  norm_num [table1]

/-- Table 1 with `c = 0.1`, so that `c a = 0.036 < μ₁`. -/
noncomputable def lowConversion : Params := { table1 with c := 0.1 }

-- With `c = 0.1`, `(c a - μ₁) (1 - m) ū < 0 < μ₁ s - c a η A`, so `E₁` is locally exponentially
-- stable.
example : IsLocallyExponentiallyStable lowConversion.field lowConversion.e₁ := by
  have hP : lowConversion.Admissible := by
    constructor <;> norm_num [lowConversion, table1]
  refine (Params.e₁_stability hP).1 ?_
  have hu : lowConversion.uBar = 19 := by norm_num [Params.uBar, lowConversion, table1]
  have hs : lowConversion.s = 11 / 20 := by norm_num [Params.s, lowConversion, table1]
  rw [hu, hs]
  norm_num [lowConversion, table1]

/-- Table 1 with `A = 275`, so that `μ₁ s = 0.7375 < c a η A = 4.455`. -/
noncomputable def moreFood : Params := { table1 with A := 275 }

private theorem moreFood_admissible : moreFood.Admissible := by
  constructor <;> norm_num [moreFood, table1]

private theorem moreFood_exists :
    moreFood.μ₁ * moreFood.s < moreFood.c * moreFood.a * moreFood.η * moreFood.A := by
  norm_num [Params.s, moreFood, table1]

-- With `A = 275`, a prey-free equilibrium exists.
example : ∃ v, 0 < v ∧ moreFood.field ![0, v] = 0 :=
  (Params.preyFree moreFood_admissible).1.2 moreFood_exists

-- It is `(0, 10)`: `c a η A · 10 / (s + 10 l) = 44.55 / 7.425 = 6 = 10 μ₁ + 100 μ₂`.
private theorem moreFood_field : moreFood.field ![0, 10] = 0 := by
  funext i
  fin_cases i <;> norm_num [Params.field, Params.den, Params.s, moreFood, table1]

-- So `ṽ = 10`, where the stability expression is positive and `E₂` is locally exponentially
-- stable.
example : IsLocallyExponentiallyStable moreFood.field moreFood.e₂ := by
  have hv : moreFood.vTilde = 10 :=
    (((Params.preyFree moreFood_admissible).2 moreFood_exists).2.2 10 (by norm_num)
      moreFood_field).symm
  refine (Params.e₂_stability moreFood_admissible moreFood_exists).1 ?_
  rw [hv]
  norm_num [Params.e₂Expr, Params.s, moreFood, table1]

end DomainsTest.Biology.Ecology.FearRefugeAdditionalFood
