/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix

/-!
# Reproduction and invasion numbers of a dengue–Zika coinfection model

O. Olawoyin and C. Kribs model the co-circulation of dengue and Zika in a constant human
population `N_h` (birth and death rate `μ`) and a constant mosquito population `N_v` (rate
`μ_v`). Mosquito-to-human transmission rates are `β_hd` and `β_hz`, human-to-mosquito rates
`β_vd` and `β_vz`, human recovery rates `γ_d` and `γ_z`, and Zika is also transmitted sexually
between humans at rate `β_s`. Coinfected mosquitoes transmit dengue and Zika with the relative
factors `ν_d` and `ν_z`, and previous Zika (dengue) immunity multiplies susceptibility to
dengue (Zika) by `k_d` (`k_z`), with `k > 1` modelling antibody-dependent enhancement.

The infected classes are the dengue-infected `I_d`, Zika-infected `I_z` and coinfected `I_c`
humans, the dengue-infected Zika-immune `J_d` and Zika-infected dengue-immune `J_z` humans, and
the dengue-infected `I_dv`, Zika-infected `I_zv` and coinfected `I_cv` mosquitoes; in that order
they index the next-generation matrices of this module.

## Main definitions

* `Model`: the parameters of the system.
* `dengueNumber M = (N_v / N_h)(β_vd / μ_v)(β_hd / (μ + γ_d))`, the two-generation dengue
  number `R_d`, and `dengueRoot M = √(R_d)`, its per-generation root `ρ_d`.
* `zikaNumber M`, the Zika number `R_z = ρ_z`, which combines sexual transmission with the
  vector cycle.
* `basicReproductionNumber M = max (ρ_d) (R_z)`.
* `dfeF`, `dfeV`: the new-infection and transition matrices at the disease-free equilibrium.
* `ZikaOnlyEquilibrium`: the Zika-only boundary equilibrium of the system.
* `vectorFactorDengue`, `humanFactorDengue`: the averages `K_vd` and `K_hd` of relative dengue
  infectivity of mosquitoes and humans at that equilibrium, and
  `dengueInvasionNumber = R_d K_vd K_hd`.
* `irnDengueF`, `irnDengueV`: the matrices of the dengue invasion computation there.

## Main results

* `zikaNumber_quadratic`: `R_z` is the positive root of
  `ρ² - (β_s / (μ + γ_z)) ρ - (N_v β_vz β_hz) / (N_h μ_v (μ + γ_z)) = 0`.
* `vectorFactorDengue_eq_one` and `humanFactorDengue_eq_one`: with `ν_d = 1` and `k_d = 1` both
  averages are `1`, so the dengue invasion number is the dengue number.

The remaining clauses of the page — that `R₀` and `R̃_d` are the spectral radii of the two
next-generation matrices — are stated in
`WantedExt.Biology.Epidemiology.DengueZikaCoinfectionWanted`.

## References

* O. Olawoyin and C. Kribs, "Coinfection, Altered Vector Infectivity, and Antibody-Dependent
  Enhancement: The Dengue-Zika Interplay", *Bulletin of Mathematical Biology* 82(1) (2020) 13,
  <https://doi.org/10.1007/s11538-019-00681-2>: Tables 1 and 3, Lemma 1, Theorem 1, and the
  sections "Basic Reproductive Number" and "IRNs".
* P. van den Driessche and J. Watmough, "Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission", *Mathematical Biosciences* 180
  (2002), 29–48, for the next-generation construction, as
  `MathlibExt.Biology.Epidemiology.NextGenerationMatrix` records it.
-/

open Matrix Real

@[expose] public section

namespace Domains.Biology.Epidemiology.DengueZikaCoinfection

/-- **Parameters of the dengue–Zika coinfection model.**

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, Tables 1 and 2. -/
structure Model where
  /-- Total human population. -/
  Nh : ℝ
  /-- Total mosquito population. -/
  Nv : ℝ
  /-- Human birth and death rate. -/
  μ : ℝ
  /-- Mosquito birth and death rate. -/
  μv : ℝ
  /-- Mosquito-to-human dengue transmission rate. -/
  βhd : ℝ
  /-- Mosquito-to-human Zika transmission rate. -/
  βhz : ℝ
  /-- Human-to-mosquito dengue transmission rate. -/
  βvd : ℝ
  /-- Human-to-mosquito Zika transmission rate. -/
  βvz : ℝ
  /-- Human dengue recovery rate. -/
  γd : ℝ
  /-- Human Zika recovery rate. -/
  γz : ℝ
  /-- Sexual Zika transmission rate between humans. -/
  βs : ℝ
  /-- Relative dengue infectivity of a coinfected mosquito. -/
  νd : ℝ
  /-- Relative Zika infectivity of a coinfected mosquito. -/
  νz : ℝ
  /-- Relative dengue susceptibility of a human immune to Zika (antibody-dependent
  enhancement). -/
  kd : ℝ
  /-- Relative Zika susceptibility of a human immune to dengue (antibody-dependent
  enhancement). -/
  kz : ℝ

namespace Model

variable (M : Model)

/-- **Dengue number** `R_d = (N_v / N_h)(β_vd / μ_v)(β_hd / (μ + γ_d))`: the expected number of
dengue infections one dengue-infected human causes over the two-generation human–mosquito–human
cycle.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, Lemma 1. -/
noncomputable def dengueNumber : ℝ :=
  M.Nv / M.Nh * (M.βvd / M.μv) * (M.βhd / (M.μ + M.γd))

/-- **Per-generation dengue number** `ρ_d = √(R_d)`, the spectral radius of the dengue block of
the next-generation matrix at the disease-free equilibrium.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, section "Basic
Reproductive Number". -/
noncomputable def dengueRoot : ℝ := √(M.dengueNumber)

/-- **Zika number** `R_z = ½[β_s/(μ+γ_z) + √((β_s/(μ+γ_z))² + 4 (N_v/N_h)(β_vz/μ_v)
(β_hz/(μ+γ_z)))]`: sexual transmission within the human population combined with the vector
cycle.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, Theorem 1 and section
"Basic Reproductive Number". -/
noncomputable def zikaNumber : ℝ :=
  (M.βs / (M.μ + M.γz) +
    √((M.βs / (M.μ + M.γz)) ^ 2 +
      4 * (M.Nv / M.Nh) * (M.βvz / M.μv) * (M.βhz / (M.μ + M.γz)))) / 2

/-- **Basic reproduction number** `R₀ = max{ρ_d, R_z}`.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, section "Basic
Reproductive Number". -/
noncomputable def basicReproductionNumber : ℝ := max M.dengueRoot M.zikaNumber

/-- **New infections at the disease-free equilibrium.** The matrix `F` of the next-generation
construction, in the order `I_d, I_z, I_c, J_d, J_z, I_dv, I_zv, I_cv`.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, section "Basic
Reproductive Number" (the matrix `F`). -/
noncomputable def dfeF : Matrix (Fin 8) (Fin 8) ℝ :=
  !![0, 0, 0, 0, 0, M.βhd, 0, M.βhd * M.νd;
     0, M.βs, M.βs, 0, M.βs, 0, M.βhz, M.βhz * M.νz;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     M.βvd * M.Nv / M.Nh, 0, M.βvd * M.Nv / M.Nh, M.βvd * M.Nv / M.Nh, 0, 0, 0, 0;
     0, M.βvz * M.Nv / M.Nh, M.βvz * M.Nv / M.Nh, 0, M.βvz * M.Nv / M.Nh, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0]

/-- **Transitions at the disease-free equilibrium.** The matrix `V` of the next-generation
construction, in the same order as `dfeF`: coinfected humans leave `I_c` for `J_d` at the Zika
recovery rate `γ_z` and for `J_z` at the dengue recovery rate `γ_d`.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, section "Basic
Reproductive Number" (the matrix `V`). -/
noncomputable def dfeV : Matrix (Fin 8) (Fin 8) ℝ :=
  !![M.γd + M.μ, 0, 0, 0, 0, 0, 0, 0;
     0, M.γz + M.μ, 0, 0, 0, 0, 0, 0;
     0, 0, M.γd + M.γz + M.μ, 0, 0, 0, 0, 0;
     0, 0, -M.γz, M.γd + M.μ, 0, 0, 0, 0;
     0, 0, -M.γd, 0, M.γz + M.μ, 0, 0, 0;
     0, 0, 0, 0, 0, M.μv, 0, 0;
     0, 0, 0, 0, 0, 0, M.μv, 0;
     0, 0, 0, 0, 0, 0, 0, M.μv]

end Model

open Model

/-- **The Zika-only boundary equilibrium.** The nonzero coordinates `S_h`, `I_z`, `R_z` of the
humans and `S_v`, `I_zv` of the mosquitoes, with every dengue class and both coinfected classes
zero; the relations are those of the source's equilibrium table, together with the conservation
of the two populations.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, Table 3 (the Zika-only
equilibrium). -/
structure ZikaOnlyEquilibrium (M : Model) (Sh Iz Rz Sv Izv : ℝ) : Prop where
  /-- The Zika prevalence in humans is positive. -/
  infected_pos : 0 < Iz
  /-- `S_h = μ N_h² / (β_hz I_zv + β_s I_z + μ N_h)`. -/
  susceptible_human : Sh * (M.βhz * Izv + M.βs * Iz + M.μ * M.Nh) = M.μ * M.Nh ^ 2
  /-- `R_z = (γ_z / μ) I_z`. -/
  recovered_human : M.μ * Rz = M.γz * Iz
  /-- `S_v = μ_v N_v N_h / (β_vz I_z + μ_v N_h)`. -/
  susceptible_vector : Sv * (M.βvz * Iz + M.μv * M.Nh) = M.μv * M.Nv * M.Nh
  /-- `I_zv = β_vz I_z N_v / (β_vz I_z + μ_v N_h)`. -/
  infected_vector : Izv * (M.βvz * Iz + M.μv * M.Nh) = M.βvz * Iz * M.Nv
  /-- The human population is constant, and the other human classes are empty. -/
  human_total : Sh + Iz + Rz = M.Nh
  /-- The mosquito population is constant, and the other mosquito classes are empty. -/
  vector_total : Sv + Izv = M.Nv

/-- **Average relative dengue infectivity of mosquitoes at the Zika-only equilibrium**, `K_vd`:
the susceptible mosquitoes that acquire Zika before dying, and those already Zika-infected,
carry the weight `ν_d`; the susceptible mosquitoes that die first carry the weight `1`.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, section "Dengue IRN". -/
noncomputable def vectorFactorDengue (M : Model) (Iz Sv Izv : ℝ) : ℝ :=
  Sv / M.Nv * (M.βvz * Iz / (M.βvz * Iz + M.μv * M.Nh) * M.νd +
      M.μv * M.Nh / (M.βvz * Iz + M.μv * M.Nh)) +
    Izv / M.Nv * M.νd

/-- **Average relative dengue susceptibility–infectivity of humans at the Zika-only
equilibrium**, `K_hd`: the susceptible humans that acquire Zika before dying and recover from it
before acquiring dengue, the Zika-infected humans that recover before acquiring dengue, and the
humans already recovered from Zika carry the weight `k_d`; the rest carry the weight `1`.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, section "Dengue IRN". -/
noncomputable def humanFactorDengue (M : Model) (Sh Iz Rz Izv : ℝ) : ℝ :=
  Sh / M.Nh * ((M.βhz * Izv + M.βs * Iz) /
        (M.βhz * Izv + M.βs * Iz + (M.μ + M.γd) * M.Nh) *
        ((M.μ + M.γd) / (M.μ + M.γd + M.γz) + M.kd * M.γz / (M.μ + M.γd + M.γz)) +
      (M.μ + M.γd) * M.Nh / (M.βhz * Izv + M.βs * Iz + (M.μ + M.γd) * M.Nh)) +
    Iz / M.Nh * ((M.μ + M.γd) / (M.μ + M.γd + M.γz) + M.kd * M.γz / (M.μ + M.γd + M.γz)) +
    Rz / M.Nh * M.kd

/-- **Dengue invasion reproduction number** `R̃_d = R_d K_vd K_hd`: the ability of dengue to
spread in a population where Zika is endemic.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, section "Dengue IRN". -/
noncomputable def dengueInvasionNumber (M : Model) (Sh Iz Rz Sv Izv : ℝ) : ℝ :=
  M.dengueNumber * vectorFactorDengue M Iz Sv Izv * humanFactorDengue M Sh Iz Rz Izv

/-- **New dengue infections at the Zika-only equilibrium.** The matrix `F` of the dengue
invasion computation, in the order `I_d, I_c, J_d, I_dv, I_cv`.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, section "Dengue IRN"
(the matrix `F`). -/
noncomputable def irnDengueF (M : Model) (Sh Iz Rz Sv Izv : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, M.βhd * Sh / M.Nh, M.νd * M.βhd * Sh / M.Nh;
     0, 0, 0, M.βhd * Iz / M.Nh, M.νd * M.βhd * Iz / M.Nh;
     0, 0, 0, M.kd * M.βhd * Rz / M.Nh, M.kd * M.νd * M.βhd * Rz / M.Nh;
     M.βvd * Sv / M.Nh, M.βvd * Sv / M.Nh, M.βvd * Sv / M.Nh, 0, 0;
     M.βvd * Izv / M.Nh, M.βvd * Izv / M.Nh, M.βvd * Izv / M.Nh, 0, 0]

/-- **Transitions of the dengue classes at the Zika-only equilibrium.** The matrix `V` of the
dengue invasion computation, in the same order as `irnDengueF`.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, section "Dengue IRN"
(the matrix `V`). -/
noncomputable def irnDengueV (M : Model) (Iz Izv : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![M.βhz * Izv / M.Nh + M.βs * Iz / M.Nh + M.γd + M.μ, 0, 0, 0, 0;
     -(M.βhz * Izv / M.Nh) - M.βs * Iz / M.Nh, M.γd + M.γz + M.μ, 0, 0, 0;
     0, -M.γz, M.γd + M.μ, 0, 0;
     0, 0, 0, M.βvz * Iz / M.Nh + M.μv, 0;
     0, 0, 0, -(M.βvz * Iz / M.Nh), M.μv]

/-- **The Zika number is the positive root of the Zika characteristic quadratic.** With
`b = β_s / (μ + γ_z)` and `c = (N_v / N_h)(β_vz / μ_v)(β_hz / (μ + γ_z)) ≥ 0`,
`R_z² - b R_z - c = 0`: sexual transmission contributes the linear term and the vector cycle
the constant one.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, Theorem 1 (the quadratic
whose positive root is `R_z`). -/
theorem zikaNumber_quadratic (M : Model)
    (hc : 0 ≤ (M.βs / (M.μ + M.γz)) ^ 2 +
      4 * (M.Nv / M.Nh) * (M.βvz / M.μv) * (M.βhz / (M.μ + M.γz))) :
    M.zikaNumber ^ 2 - M.βs / (M.μ + M.γz) * M.zikaNumber -
      M.Nv / M.Nh * (M.βvz / M.μv) * (M.βhz / (M.μ + M.γz)) = 0 := by
  have hsq : √((M.βs / (M.μ + M.γz)) ^ 2 +
      4 * (M.Nv / M.Nh) * (M.βvz / M.μv) * (M.βhz / (M.μ + M.γz))) ^ 2 =
      (M.βs / (M.μ + M.γz)) ^ 2 +
        4 * (M.Nv / M.Nh) * (M.βvz / M.μv) * (M.βhz / (M.μ + M.γz)) := Real.sq_sqrt hc
  unfold Model.zikaNumber
  nlinarith [hsq]

/-- **Without altered vector infectivity the mosquito factor is one.** At `ν_d = 1` every
mosquito has the same relative dengue infectivity, so `K_vd = 1`.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, section "Dengue IRN"
("when `k_d = ν_d = 1`, `R̃_d = R_d`"). -/
theorem vectorFactorDengue_eq_one {M : Model} {Sh Iz Rz Sv Izv : ℝ}
    (h : ZikaOnlyEquilibrium M Sh Iz Rz Sv Izv) (hνd : M.νd = 1) (hNv : M.Nv ≠ 0)
    (hd : M.βvz * Iz + M.μv * M.Nh ≠ 0) :
    vectorFactorDengue M Iz Sv Izv = 1 := by
  have htot := h.vector_total
  unfold vectorFactorDengue
  rw [hνd]
  field_simp
  nlinarith [htot]

/-- **Without antibody-dependent enhancement the human factor is one.** At `k_d = 1` every
human has the same relative dengue susceptibility, so `K_hd = 1`.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, section "Dengue IRN"
("when `k_d = ν_d = 1`, `R̃_d = R_d`"). -/
theorem humanFactorDengue_eq_one {M : Model} {Sh Iz Rz Sv Izv : ℝ}
    (h : ZikaOnlyEquilibrium M Sh Iz Rz Sv Izv) (hkd : M.kd = 1) (hNh : M.Nh ≠ 0)
    (hd : M.βhz * Izv + M.βs * Iz + (M.μ + M.γd) * M.Nh ≠ 0)
    (hg : M.μ + M.γd + M.γz ≠ 0) :
    humanFactorDengue M Sh Iz Rz Izv = 1 := by
  have htot := h.human_total
  have hD : M.βhz * Izv + M.βs * Iz + M.Nh * (M.μ + M.γd) ≠ 0 := by
    rw [mul_comm M.Nh (M.μ + M.γd)]; exact hd
  unfold humanFactorDengue
  rw [hkd]
  field_simp
  exact htot

/-- **Without either interaction the dengue invasion number is the dengue number.** At
`ν_d = k_d = 1`, `R̃_d = R_d`.

Source: O. Olawoyin and C. Kribs, *Bull. Math. Biol.* 82(1) (2020) 13, section "Dengue IRN". -/
theorem dengueInvasionNumber_eq_dengueNumber {M : Model} {Sh Iz Rz Sv Izv : ℝ}
    (h : ZikaOnlyEquilibrium M Sh Iz Rz Sv Izv) (hνd : M.νd = 1) (hkd : M.kd = 1)
    (hNh : M.Nh ≠ 0) (hNv : M.Nv ≠ 0)
    (hdv : M.βvz * Iz + M.μv * M.Nh ≠ 0)
    (hdh : M.βhz * Izv + M.βs * Iz + (M.μ + M.γd) * M.Nh ≠ 0)
    (hg : M.μ + M.γd + M.γz ≠ 0) :
    dengueInvasionNumber M Sh Iz Rz Sv Izv = M.dengueNumber := by
  rw [dengueInvasionNumber, vectorFactorDengue_eq_one h hνd hNv hdv,
    humanFactorDengue_eq_one h hkd hNh hdh hg, mul_one, mul_one]

end Domains.Biology.Epidemiology.DengueZikaCoinfection
