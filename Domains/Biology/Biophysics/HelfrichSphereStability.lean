/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Second variation of the Helfrich sphere

For bending modulus $k_c > 0$, radius $R > 0$, spontaneous curvature $c_0 \in \mathbb{R}$
and pressure difference $p \in \mathbb{R}$, the $l = 0$ coefficient in the spherical
second-variation formula is $q_0(p) = R(p + 2k_c c_0/R^2)$. It is nonnegative exactly
when $p \ge p_c - 12k_c/R^3$, where $p_c = 2k_c(6-c_0 R)/R^3$. The algebra uses only
$R > 0$; the statement retains $k_c > 0$ from the vesicle model.

The lower bound for the zero mode is separate from the upper bound $p \le p_c$ for
simultaneous nonnegativity of all modes $l \ge 2$. The upper bound alone therefore does
not cover arbitrary coefficients $a_{lm}$: linearized volume preservation excludes $a_{00}$.
For $k_c,R>0$, the finite second variation is nonnegative for every expansion with $a_{00}=0$
exactly when $p \le p_c$. This is a criterion for the printed quadratic form, not a derivation
of the second variation or a nonlinear stability result.

## References

* Z. C. Tu and Z. C. Ou-Yang, *Elastic Theory of Low-Dimensional Continua and Its Applications in
  Bio- and Nano-Structures*, Journal of Computational and Theoretical Nanoscience 5 (2008),
  no. 4, pp. 422–448, §III.B.2, p. 431 (spherical mode formula immediately before Eq. (83),
  which gives the critical pressure).
* Ou-Yang Zhong-can and W. Helfrich, *Instability and Deformation of a Spherical Vesicle by
  Pressure*, Physical Review Letters 59 (1987), no. 21, pp. 2486–2488 (original critical-pressure
  result, cited at Eq. (83) in the review).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.HelfrichSphereStabilityWanted

/-- The **mode coefficient** `q_l(p) = (R/2)[l(l+1) - 2]{2k_c [l(l+1) - c₀R]/R³ - p}` of the second
variation on the sphere of radius `R`. -/
noncomputable def modeCoeff (kc c₀ R p : ℝ) (l : ℕ) : ℝ :=
  R / 2 * ((l * (l + 1) : ℝ) - 2) * (2 * kc * ((l * (l + 1) : ℝ) - c₀ * R) / R ^ 3 - p)

/-- The **critical pressure** `p_c = 2k_c(6 - c₀R)/R³`. -/
noncomputable def criticalPressure (kc c₀ R : ℝ) : ℝ :=
  2 * kc * (6 - c₀ * R) / R ^ 3

/-- **The `l = 0` mode** (Tu and Ou-Yang 2008, clarified): for `k_c > 0` and `R > 0`,
`q_0(p) = R(p + 2k_c c₀/R²)`, and `q_0(p) ≥ 0` iff `p ≥ p_c - 12k_c/R³`.

Source: Tu and Ou-Yang (2008), second variation on the sphere. -/
theorem modeCoeff_zero (kc c₀ R p : ℝ) (hkc : 0 < kc) (hR : 0 < R) :
    modeCoeff kc c₀ R p 0 = R * (p + 2 * kc * c₀ / R ^ 2) ∧
      (0 ≤ modeCoeff kc c₀ R p 0 ↔ criticalPressure kc c₀ R - 12 * kc / R ^ 3 ≤ p) := by
  -- Keep the vesicle model's positive bending modulus; the algebra needs only `hR`.
  have _ := hkc
  have hmode : modeCoeff kc c₀ R p 0 = R * (p + 2 * kc * c₀ / R ^ 2) := by
    simp only [modeCoeff, Nat.cast_zero, zero_mul, zero_sub]
    field_simp [hR.ne']
    ring
  have hthreshold : criticalPressure kc c₀ R - 12 * kc / R ^ 3 = -(2 * kc * c₀ / R ^ 2) := by
    unfold criticalPressure
    field_simp [hR.ne']
    ring
  refine ⟨hmode, ?_⟩
  rw [hmode, hthreshold, mul_nonneg_iff_of_pos_left hR, neg_le_iff_add_nonneg]


/-- **Critical pressure times the radius cubed.** At nonzero radius, multiplying the critical
pressure by $R^3$ gives $2k_c(6-c_0 R)$. -/
theorem criticalPressure_mul_cube (kc c₀ R : ℝ) (hR : R ≠ 0) :
    criticalPressure kc c₀ R * R ^ 3 = 2 * kc * (6 - c₀ * R) :=
  div_mul_cancel₀ _ (pow_ne_zero _ hR)

/-- **Pressure gap in a spherical mode.** At nonzero radius, the pressure factor in $q_l(p)$ is
$p_c-p+2k_c(l(l+1)-6)/R^3$. For $l\ge2$ the extra term is nonnegative when $k_c,R>0$. -/
theorem modeCoeff_eq_pressureGap (kc c₀ R p : ℝ) (l : ℕ) (hR : R ≠ 0) :
    modeCoeff kc c₀ R p l = R / 2 * ((l * (l + 1) : ℝ) - 2) *
      (criticalPressure kc c₀ R - p + 2 * kc * ((l * (l + 1) : ℝ) - 6) / R ^ 3) := by
  unfold modeCoeff
  have hc := criticalPressure_mul_cube kc c₀ R hR
  have hgap : 2 * kc * ((l * (l + 1) : ℝ) - c₀ * R) / R ^ 3 - p =
      criticalPressure kc c₀ R - p + 2 * kc * ((l * (l + 1) : ℝ) - 6) / R ^ 3 := by
    field_simp [hR]
    linear_combination -hc
  rw [hgap]

/-- **Nonnegative higher modes.** For positive bending modulus and radius, every mode of degree
at least two has nonnegative coefficient at or below the critical pressure. -/
theorem modeCoeff_nonneg_of_le_criticalPressure (kc c₀ R p : ℝ) (l : ℕ)
    (hkc : 0 < kc) (hR : 0 < R) (hl : 2 ≤ l) (hp : p ≤ criticalPressure kc c₀ R) :
    0 ≤ modeCoeff kc c₀ R p l := by
  rw [modeCoeff_eq_pressureGap _ _ _ _ _ hR.ne']
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h6 : (6 : ℝ) ≤ l * ((l : ℝ) + 1) := by
    calc
      (6 : ℝ) = 2 * 3 := by norm_num
      _ ≤ l * ((l : ℝ) + 1) := mul_le_mul hl' (by linarith) (by norm_num) (by positivity)
  exact mul_nonneg (mul_nonneg (by positivity) (by linarith))
    (add_nonneg (sub_nonneg.mpr hp) (div_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr h6)) (by positivity)))

/-- The second variation `δ²F = ∑_{l < L} ∑_{|m| ≤ l} |a_{lm}|² q_l(p)` of the finite expansion
with coefficients `a l m` (`m` ranging over `2l + 1` values). -/
noncomputable def secondVariation (kc c₀ R p : ℝ) (L : ℕ) (a : (l : ℕ) → Fin (2 * l + 1) → ℂ) :
    ℝ :=
  ∑ l ∈ Finset.range L, ∑ m : Fin (2 * l + 1), ‖a l m‖ ^ 2 * modeCoeff kc c₀ R p l

/-- **Second variation of a single mode.** If all coefficients inside the cutoff vanish except
possibly at $(l,m)$, where $l<L$, the variation is the contribution of that mode. -/
theorem secondVariation_single_mode (kc c₀ R p : ℝ) {L l : ℕ}
    {a : (i : ℕ) → Fin (2 * i + 1) → ℂ} (m : Fin (2 * l + 1)) (hl : l < L)
    (ha : ∀ i < L, ∀ n : Fin (2 * i + 1), i ≠ l ∨ n.val ≠ m.val → a i n = 0) :
    secondVariation kc c₀ R p L a = ‖a l m‖ ^ 2 * modeCoeff kc c₀ R p l := by
  classical
  unfold secondVariation
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr hl)]
  · exact Finset.sum_eq_single_of_mem m (Finset.mem_univ _) fun n _ hn => by
      simp [ha l hl n (Or.inr fun h => hn (Fin.ext h))]
  · intro i hi hil
    exact Finset.sum_eq_zero fun n _ => by simp [ha i (Finset.mem_range.mp hi) n (Or.inl hil)]

/-- **Semidefinite stability criterion** (Ou-Yang and Helfrich 1987; Tu and Ou-Yang 2008): for
`k_c > 0` and `R > 0`, the second variation is nonnegative on every finite expansion with
`a_{00} = 0` (linearized volume preservation) iff `p ≤ p_c = 2k_c(6 - c₀R)/R³`.

Source: Tu and Ou-Yang (2008), critical pressure; Ou-Yang and Helfrich (1987). -/
theorem secondVariation_nonneg_iff (kc c₀ R p : ℝ) (hkc : 0 < kc) (hR : 0 < R) :
    (∀ (L : ℕ) (a : (l : ℕ) → Fin (2 * l + 1) → ℂ), a 0 0 = 0 →
        0 ≤ secondVariation kc c₀ R p L a) ↔ p ≤ criticalPressure kc c₀ R := by
  constructor
  · intro h
    let a (l : ℕ) (m : Fin (2 * l + 1)) : ℂ := if l = 2 ∧ m.val = 0 then 1 else 0
    have ha : a 0 0 = 0 := by simp [a]
    have hs : ∀ i < 3, ∀ n : Fin (2 * i + 1), i ≠ 2 ∨ n.val ≠ 0 → a i n = 0 := by
      intro i _ n hn
      rcases hn with hn | hn
      · simp [a, hn]
      · have hn' : n ≠ 0 := fun h => hn (by simp [h])
        simp [a, hn']
    have h2 := h 3 a ha
    rw [secondVariation_single_mode kc c₀ R p (0 : Fin (2 * 2 + 1)) (by decide) hs] at h2
    have hmode : modeCoeff kc c₀ R p 2 = 2 * R * (criticalPressure kc c₀ R - p) := by
      rw [modeCoeff_eq_pressureGap _ _ _ _ _ hR.ne']
      norm_num [show R / 2 * 4 = 2 * R by ring]
    simp only [a, Fin.val_zero, and_self, ↓reduceIte, norm_one, one_pow, one_mul, hmode] at h2
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h2 (by positivity))
  · intro hp L a ha
    unfold secondVariation
    refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => ?_
    rcases l with _ | _ | l
    · have hm : m = 0 := by
        apply Fin.ext
        have hm := m.isLt
        omega
      simp [hm, ha]
    · rw [modeCoeff_eq_pressureGap _ _ _ _ _ hR.ne']
      norm_num
    · exact mul_nonneg (sq_nonneg _)
        (modeCoeff_nonneg_of_le_criticalPressure _ _ _ _ _ hkc hR (by omega) hp)

end WantedExt.Biology.Biophysics.HelfrichSphereStabilityWanted
