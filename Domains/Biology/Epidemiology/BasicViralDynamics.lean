/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The basic viral dynamics model and its within-host basic reproductive number

Uninfected target cells `T`, productively infected cells `I` and free virus `V` evolve by

`T' = λ - β T V - d_T T`,   `I' = β T V - d_I I`,   `V' = k I - c V`,

with constant target-cell supply `λ`, target-cell death rate `d_T`, infectivity `β`,
infected-cell death rate `d_I`, virion production rate `k` per infected cell and virion clearance
rate `c` (`field`). The within-host basic reproductive number is `R₀ = λ β k / (d_T d_I c)`
(`R0`).

## Main definitions

* `field lam dT β dI k c x`: the right-hand side of the model at the state `x = (T, I, V)`.
* `R0 lam dT β dI k c`: the within-host basic reproductive number.

## Main result

* `equilibria_and_treatment_threshold`: for positive parameters, the infection-free equilibrium
  `(λ / d_T, 0, 0)` is the only equilibrium with `I = 0`; the only equilibrium with `I ≠ 0` is
  `(T*, I*, V*)` with `T* = d_I c / (β k) = λ / (d_T R₀)`, `I* = (λ / d_I) (1 - 1 / R₀)` and
  `V* = (k / c) I*`; an equilibrium with `I > 0` exists if and only if `R₀ > 1`, and then
  `T*, I*, V* > 0`; replacing `β` by `(1 - ε) β` multiplies `R₀` by `1 - ε`, and the treated
  number is below `1` exactly when `ε > 1 - 1 / R₀`.

The stability of the equilibria at the threshold `R₀ = 1` is not stated here.

## References

* A. L. Hill, D. I. S. Rosenbloom, M. A. Nowak and R. F. Siliciano, *Insight into treatment of
  HIV infection from viral dynamics models*, Immunological Reviews 285 (2018), 9–25, Section 1.1,
  Equations (1) and (2), https://doi.org/10.1111/imr.12698. The equilibria and the treatment
  threshold are derived here.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.BasicViralDynamics

/-- **The basic viral dynamics model.** The right-hand side of
`T' = λ - β T V - d_T T`, `I' = β T V - d_I I`, `V' = k I - c V` at the state
`x = (T, I, V)` (`x 0 = T` uninfected target cells, `x 1 = I` productively infected cells,
`x 2 = V` free virus), with constant target-cell supply rate `λ` (`lam`), target-cell death rate
`d_T`, infectivity `β`, infected-cell death rate `d_I`, virion production rate `k` per infected
cell and virion clearance rate `c`. The model takes these parameters positive and the state
nonnegative; the definition accepts any reals.

Source: A. L. Hill, D. I. S. Rosenbloom, M. A. Nowak and R. F. Siliciano, Immunological Reviews
285 (2018), 9–25, Section 1.1, Equation (1). -/
noncomputable def field (lam dT β dI k c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![lam - β * x 0 * x 2 - dT * x 0, β * x 0 * x 2 - dI * x 1, k * x 1 - c * x 2]

/-- **Within-host basic reproductive number.** For the basic viral dynamics model (`field`) with
target-cell supply rate `λ` (`lam`), target-cell death rate `d_T`, infectivity `β`,
infected-cell death rate `d_I`, virion production rate `k` and virion clearance rate `c`,
`R₀ = λ β k / (d_T d_I c)`, with Lean's convention `x / 0 = 0`.

Source: A. L. Hill, D. I. S. Rosenbloom, M. A. Nowak and R. F. Siliciano, Immunological Reviews
285 (2018), 9–25, Section 1.1, Equation (2). -/
noncomputable def R0 (lam dT β dI k c : ℝ) : ℝ :=
  lam * β * k / (dT * dI * c)

variable {lam dT β dI k c : ℝ}

lemma field_eq_zero_iff {x : Fin 3 → ℝ} :
    field lam dT β dI k c x = 0 ↔
      lam - β * x 0 * x 2 - dT * x 0 = 0 ∧ β * x 0 * x 2 - dI * x 1 = 0 ∧
        k * x 1 - c * x 2 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [field] using congrFun h 0, by simpa [field] using congrFun h 1,
      by simpa [field] using congrFun h 2⟩
  · rintro ⟨h₀, h₁, h₂⟩
    funext i
    fin_cases i <;> simpa [field]

lemma infected_level_eq (hlam : 0 < lam) (hβ : 0 < β) (hdI : 0 < dI) (hk : 0 < k) :
    lam / dI * (1 - 1 / R0 lam dT β dI k c) = (lam - dT * (dI * c / (β * k))) / dI := by
  unfold R0
  field_simp

lemma field_vec_eq_zero (hc : c ≠ 0) {D J : ℝ} (hkey : β * D * (k / c) = dI)
    (hJ : dI * J = lam - dT * D) : field lam dT β dI k c ![D, J, k / c * J] = 0 := by
  have hcJ : c * (k / c * J) = k * J := by field_simp
  refine field_eq_zero_iff.2 ⟨?_, ?_, ?_⟩
  · change lam - β * D * (k / c * J) - dT * D = 0
    linear_combination (-J) * hkey - hJ
  · change β * D * (k / c * J) - dI * J = 0
    linear_combination J * hkey
  · change k * J - c * (k / c * J) = 0
    linear_combination -hcJ

/-- **Equilibria and treatment threshold of the basic viral dynamics model.** Let the
target-cell supply rate `λ` (`lam`), target-cell death rate `d_T`, infectivity `β`,
infected-cell death rate `d_I`, virion production rate `k` and virion clearance rate `c` be
positive, let `R₀ = λ β k / (d_T d_I c)`, and let
`T* = d_I c / (β k)`, `I* = (λ / d_I) (1 - 1 / R₀)` and `V* = (k / c) I*`. For the right-hand
side `F` of `T' = λ - β T V - d_T T`, `I' = β T V - d_I I`, `V' = k I - c V` on states
`x = (T, I, V) ∈ ℝ³`:

* the infection-free state `(λ / d_T, 0, 0)` is an equilibrium, and it is the only equilibrium
  with `I = 0`;
* every equilibrium with `I ≠ 0` is `(T*, I*, V*)`, and `(T*, I*, V*)` is an equilibrium;
* `T* = λ / (d_T R₀)`;
* an equilibrium with `I > 0` exists if and only if `R₀ > 1`, and if `R₀ > 1` then
  `T* > 0`, `I* > 0` and `V* > 0`;
* for every real `ε`, replacing `β` by `(1 - ε) β`, as a treatment that blocks a fraction `ε`
  of new infections does, gives the reproductive number `(1 - ε) R₀`, and `(1 - ε) R₀ < 1` if
  and only if `ε > 1 - 1 / R₀`.

Source: A. L. Hill, D. I. S. Rosenbloom, M. A. Nowak and R. F. Siliciano, *Insight into
treatment of HIV infection from viral dynamics models*, Immunological Reviews 285 (2018), 9–25,
Section 1.1, Equations (1) and (2), with treatment changing `β` (Figure 2). The equilibria, the
existence criterion and the treatment threshold are derived here. -/
theorem equilibria_and_treatment_threshold (hlam : 0 < lam) (hdT : 0 < dT) (hβ : 0 < β)
    (hdI : 0 < dI) (hk : 0 < k) (hc : 0 < c) :
    field lam dT β dI k c ![lam / dT, 0, 0] = 0 ∧
    (∀ x : Fin 3 → ℝ, field lam dT β dI k c x = 0 → x 1 = 0 → x = ![lam / dT, 0, 0]) ∧
    (∀ x : Fin 3 → ℝ, field lam dT β dI k c x = 0 → x 1 ≠ 0 →
      x = ![dI * c / (β * k), lam / dI * (1 - 1 / R0 lam dT β dI k c),
        k / c * (lam / dI * (1 - 1 / R0 lam dT β dI k c))]) ∧
    field lam dT β dI k c ![dI * c / (β * k), lam / dI * (1 - 1 / R0 lam dT β dI k c),
        k / c * (lam / dI * (1 - 1 / R0 lam dT β dI k c))] = 0 ∧
    dI * c / (β * k) = lam / (dT * R0 lam dT β dI k c) ∧
    ((∃ x : Fin 3 → ℝ, field lam dT β dI k c x = 0 ∧ 0 < x 1) ↔ 1 < R0 lam dT β dI k c) ∧
    (1 < R0 lam dT β dI k c → 0 < dI * c / (β * k) ∧
      0 < lam / dI * (1 - 1 / R0 lam dT β dI k c) ∧
      0 < k / c * (lam / dI * (1 - 1 / R0 lam dT β dI k c))) ∧
    ∀ ε : ℝ, R0 lam dT ((1 - ε) * β) dI k c = (1 - ε) * R0 lam dT β dI k c ∧
      ((1 - ε) * R0 lam dT β dI k c < 1 ↔ 1 - 1 / R0 lam dT β dI k c < ε) := by
  have hR : 0 < R0 lam dT β dI k c := by unfold R0; positivity
  have hI := infected_level_eq (dT := dT) (c := c) hlam hβ hdI hk
  have hkey : β * (dI * c / (β * k)) * (k / c) = dI := by field_simp
  have hJ : dI * (lam / dI * (1 - 1 / R0 lam dT β dI k c)) = lam - dT * (dI * c / (β * k)) := by
    rw [hI]
    field_simp
  have hstar := field_vec_eq_zero (lam := lam) (dT := dT) hc.ne' hkey hJ
  have hinf : ∀ x : Fin 3 → ℝ, field lam dT β dI k c x = 0 → x 1 ≠ 0 →
      x = ![dI * c / (β * k), lam / dI * (1 - 1 / R0 lam dT β dI k c),
        k / c * (lam / dI * (1 - 1 / R0 lam dT β dI k c))] := by
    intro x hx h1
    obtain ⟨e₀, e₁, e₂⟩ := field_eq_zero_iff.1 hx
    have hx2 : x 2 = k / c * x 1 := by
      rw [div_mul_eq_mul_div, eq_div_iff hc.ne']
      linear_combination -e₂
    have h' : x 1 * (β * k * x 0 - c * dI) = 0 := by
      linear_combination c * e₁ + β * x 0 * e₂
    have hx0' : β * k * x 0 = c * dI := by
      have := (mul_eq_zero.1 h').resolve_left h1
      linarith
    have hx0 : x 0 = dI * c / (β * k) := by
      rw [eq_div_iff (by positivity)]
      linear_combination hx0'
    have hx1 : x 1 = lam / dI * (1 - 1 / R0 lam dT β dI k c) := by
      rw [hI, ← hx0, eq_div_iff hdI.ne']
      linear_combination -e₀ - e₁
    funext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2.trans (by rw [hx1]; rfl)
  have hpos : 1 < R0 lam dT β dI k c → 0 < dI * c / (β * k) ∧
      0 < lam / dI * (1 - 1 / R0 lam dT β dI k c) ∧
      0 < k / c * (lam / dI * (1 - 1 / R0 lam dT β dI k c)) := by
    intro h
    have h1 : 1 / R0 lam dT β dI k c < 1 := by rw [div_lt_one hR]; exact h
    have h2 : 0 < 1 - 1 / R0 lam dT β dI k c := by linarith
    have h3 : 0 < lam / dI * (1 - 1 / R0 lam dT β dI k c) := mul_pos (div_pos hlam hdI) h2
    exact ⟨by positivity, h3, mul_pos (div_pos hk hc) h3⟩
  refine ⟨?_, ?_, hinf, hstar, ?_, ⟨?_, ?_⟩, hpos, fun ε => ⟨?_, ?_⟩⟩
  · refine field_eq_zero_iff.2 ⟨?_, ?_, ?_⟩
    · change lam - β * (lam / dT) * 0 - dT * (lam / dT) = 0
      field_simp
      ring
    · change β * (lam / dT) * 0 - dI * 0 = 0
      ring
    · change k * 0 - c * 0 = 0
      ring
  · intro x hx h1
    obtain ⟨e₀, e₁, e₂⟩ := field_eq_zero_iff.1 hx
    have hx2 : x 2 = 0 := by
      have : c * x 2 = 0 := by linear_combination -e₂ + k * h1
      exact (mul_eq_zero.1 this).resolve_left hc.ne'
    have hx0 : x 0 = lam / dT := by
      rw [eq_div_iff hdT.ne']
      linear_combination -e₀ - β * x 0 * hx2
    funext i
    fin_cases i
    · exact hx0
    · exact h1
    · exact hx2
  · rw [eq_div_iff (mul_pos hdT hR).ne']
    unfold R0
    field_simp
  · rintro ⟨x, hx, h1⟩
    rw [hinf x hx h1.ne'] at h1
    have h2 : 0 < 1 - 1 / R0 lam dT β dI k c :=
      (pos_iff_pos_of_mul_pos h1).1 (div_pos hlam hdI)
    have : 1 / R0 lam dT β dI k c < 1 := by linarith
    rwa [div_lt_one hR] at this
  · intro h
    exact ⟨_, hstar, (hpos h).2.1⟩
  · unfold R0
    ring
  · rw [← lt_div_iff₀ hR]
    constructor <;> intro h <;> linarith

end Domains.Biology.Epidemiology.BasicViralDynamics
