/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.LinearMultistep
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Analysis.ODE.OneStepStability
import Mathlib.Tactic.Ring

/-!
# Zero-stability of linear multistep methods

Zero-stability concerns perturbations of the starting samples with the field and step held
fixed. The bound is uniform over all sufficiently small positive steps on a fixed interval.
The maximum initial discrepancy is the sup norm on the finite tuple of starting samples.

## References

* Endre Süli, *Numerical Solution of Ordinary Differential Equations*, 2 March 2022, §3,
  equation (37), and §3.2, Definition 4, equation (43), p. 24, and Example 4(a), p. 26.
  <https://people.maths.ox.ac.uk/suli/nsodes.pdf>. We use a Lipschitz bound for all real states
  on the time interval and a step ceiling with strict contraction factor less than one.
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical.LinearMultistep

variable {k : ℕ}

/-- **Zero-stability on a finite interval.** Let `k > 0` and let the real coefficients
satisfy `α k ≠ 0` and `α 0 ≠ 0 ∨ β 0 ≠ 0`. The method is zero-stable for `f` on `[x₀, X]` if
`x₀ ≤ X`, `f` is jointly continuous on `[x₀, X] × ℝ`, and there exist `L, K ≥ 0` and `h₀ > 0`
such that `f x` is `L`-Lipschitz for every `x ∈ [x₀, X]`, `h₀ * |β k| * L < |α k|`, and
for every `0 < h ≤ h₀` and every two traces `y, z` at step `h` with starts `a, b`,
`|y n - z n| ≤ K * ‖a - b‖` for all `n : ℕ` with `x₀ + n*h ≤ X`. The norm on the `k`
starting values is the maximum norm.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, version
of 2 March 2022, §3.2, Definition 4, (43); here the Lipschitz bound is global in the state on the
time strip, and the positive step ceiling satisfies the strict implicit-step bound. -/
def IsZeroStable (hk : 0 < k) (α β : Fin (k + 1) → ℝ) (hα : α (Fin.last k) ≠ 0)
    (hfirst : α 0 ≠ 0 ∨ β 0 ≠ 0) (f : ℝ → ℝ → ℝ) (x₀ X : ℝ) : Prop :=
  x₀ ≤ X ∧ ContinuousOn (Function.uncurry f) (Set.Icc x₀ X ×ˢ Set.univ) ∧
    ∃ (L K : NNReal) (h₀ : ℝ), (∀ x ∈ Set.Icc x₀ X, LipschitzWith L (f x)) ∧
      0 < h₀ ∧ h₀ * |β (Fin.last k)| * L < |α (Fin.last k)| ∧
      ∀ h ∈ Set.Ioc 0 h₀, ∀ (a b : Fin k → ℝ) (y z : ℕ → ℝ),
        (linearMultistepMethod k hk α β hα hfirst).IsTrace f x₀ X h a y →
        (linearMultistepMethod k hk α β hα hfirst).IsTrace f x₀ X h b z →
        ∀ n : ℕ, x₀ + n * h ≤ X → |y n - z n| ≤ K * ‖a - b‖

variable {hk : 0 < k} {α β : Fin (k + 1) → ℝ} {hα : α (Fin.last k) ≠ 0}
  {hfirst : α 0 ≠ 0 ∨ β 0 ≠ 0} {f : ℝ → ℝ → ℝ} {x₀ X : ℝ}

/-- **Uniform perturbation of starting values.** Suppose the scalar `k`-step method is
zero-stable for `f` on `[x₀, X]`. There is a ceiling `h₀ > 0` such that for every `ε > 0`
there is a `δ > 0` that works for every step `0 < h ≤ h₀`: for any two traces `y, z` of that
method and field with respective starts `a, b` at step `h`, if `‖a - b‖ < δ` in the maximum
norm, then `|y n - z n| < ε` for every `n : ℕ` with `x₀ + n*h ≤ X`.

Source: derived here from E. Süli, *Numerical Solution of Ordinary Differential Equations*,
lecture notes, version of 2 March 2022, §3.2, Definition 4, (43). -/
theorem IsZeroStable.uniform_perturbation (hs : IsZeroStable hk α β hα hfirst f x₀ X) :
    ∃ h₀ > 0, ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ h ∈ Set.Ioc 0 h₀,
    ∀ (a b : Fin k → ℝ) (y z : ℕ → ℝ),
      ‖a - b‖ < δ → (linearMultistepMethod k hk α β hα hfirst).IsTrace f x₀ X h a y →
      (linearMultistepMethod k hk α β hα hfirst).IsTrace f x₀ X h b z →
      ∀ n : ℕ, x₀ + n * h ≤ X → |y n - z n| < ε := by
  obtain ⟨_, _, _, K, h₀, _, hh₀, _, hb⟩ := hs
  have hK : 0 < (K : ℝ) + 1 := add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one
  refine ⟨h₀, hh₀, fun ε hε ↦ ⟨ε / (K + 1 : ℝ), div_pos hε hK, ?_⟩⟩
  intro h hh a b y z hab hy hz n htime
  calc |y n - z n| ≤ (K : ℝ) * ‖a - b‖ := hb h hh a b y z hy hz n htime
    _ ≤ ((K : ℝ) + 1) * ‖a - b‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < ε := by simpa only [mul_comm] using (lt_div_iff₀ hK).mp hab

private lemma euler_update {h : ℝ} {a : Fin 1 → ℝ} {y : ℕ → ℝ}
    (hy : (linearMultistepMethod 1 (by decide) ![-1, 1] ![1, 0]
      (by norm_num [Fin.last]) (Or.inl (by norm_num))).IsTrace f x₀ X h a y)
    (j : ℕ) (hj : x₀ + ((j + 1 : ℕ) : ℝ) * h ≤ X) :
    y (j + 1) = y j + h * f (x₀ + j * h) (y j) := by
  have he := LinearMultistepData.explicit_update hy
    (LinearMultistepData.isExplicit_iff.mpr (by norm_num [Fin.last])) j hj
  simpa [Fin.last, Fin.sum_univ_one, add_comm] using he

/-- **Amplification of starting errors by explicit Euler.** Suppose `L ≥ 0` and `f x` is
`L`-Lipschitz on `ℝ` for every `x ∈ [x₀, X]`. For any two explicit Euler traces `y, z` for
`f` on that interval with the same positive step `h` and respective starts `a, b`,
`|y n - z n| ≤ exp (L * (X - x₀)) * ‖a - b‖` at every `n : ℕ` with `x₀ + n*h ≤ X`.
There is no upper bound on `h` and no continuity assumption in time.

Source: the explicit exponential bound is derived here for explicit Euler (E. Süli,
*Numerical Solution of Ordinary Differential Equations*, lecture notes, version of 2 March 2022,
§3.2, Example 4(a)). -/
theorem explicitEuler_abs_sub_le {L : NNReal} {h : ℝ}
    (hf : ∀ x ∈ Set.Icc x₀ X, LipschitzWith L (f x))
    {a b : Fin 1 → ℝ} {y z : ℕ → ℝ}
    (hy : (linearMultistepMethod 1 (by decide) ![-1, 1] ![1, 0]
      (by norm_num [Fin.last]) (Or.inl (by norm_num))).IsTrace f x₀ X h a y)
    (hz : (linearMultistepMethod 1 (by decide) ![-1, 1] ![1, 0]
      (by norm_num [Fin.last]) (Or.inl (by norm_num))).IsTrace f x₀ X h b z)
    (n : ℕ) (hn : x₀ + n * h ≤ X) : |y n - z n| ≤ Real.exp (L * (X - x₀)) * ‖a - b‖ := by
  have hh := (LinearMultistepData.isTrace_iff.mp hy).2.1
  let t (j : ℕ) : ℝ := x₀ + j * h
  have hd (j : ℕ) : t (j + 1) - t j = h := by simp [t, Nat.cast_add]; ring
  have hm {i j : ℕ} (hij : i ≤ j) : t i ≤ t j :=
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh.le) _
  have hu (u : ℕ → ℝ) (c : Fin 1 → ℝ)
      (ht : (linearMultistepMethod 1 (by decide) ![-1, 1] ![1, 0]
        (by norm_num [Fin.last]) (Or.inl (by norm_num))).IsTrace f x₀ X h c u)
      (j : ℕ) (hj : j < n) : u (j + 1) = u j + (t (j + 1) - t j) • f (t j) (u j) := by
    rw [hd, smul_eq_mul]
    exact euler_update ht j ((hm (Nat.succ_le_of_lt hj)).trans hn)
  have ht₀ : t 0 = x₀ := by simp [t]
  have hbound := ODE.OneStepMethod.norm_sub_le_of_lipschitzWith
    (Φ := fun s u _ ↦ f s u) (t := t) (J := n) (δ := fun _ ↦ 0)
    (fun j _ ↦ hm (Nat.le_succ j))
    (fun j hj ↦ hf (t j) ⟨ht₀ ▸ hm (Nat.zero_le j), (hm hj.le).trans hn⟩)
    (hu y a hy) (fun j hj ↦ by simpa using hu z b hz j hj) n le_rfl
  have hi : |y 0 - z 0| ≤ ‖a - b‖ := by
    have ha : y 0 = a 0 := (LinearMultistepData.isTrace_iff.mp hy).2.2.1 (0 : Fin 1)
    have hb : z 0 = b 0 := (LinearMultistepData.isTrace_iff.mp hz).2.2.1 (0 : Fin 1)
    rw [ha, hb]
    exact norm_le_pi_norm (a - b) (0 : Fin 1)
  calc |y n - z n| ≤ Real.exp (L * (t n - x₀)) * |y 0 - z 0| := by
        simpa [ht₀, Real.norm_eq_abs] using hbound
    _ ≤ Real.exp (L * (X - x₀)) * ‖a - b‖ := by
        gcongr

/-- **Zero-stability of explicit Euler.** Let `x₀ ≤ X` and let the scalar field `f` be jointly
continuous on `[x₀, X] × ℝ`. If `f x` is `L`-Lipschitz on `ℝ` for every `x ∈ [x₀, X]`
with the same `L ≥ 0`, the one-step method with coefficients `α = (-1, 1)` and `β = (1, 0)`
is zero-stable for `f` on `[x₀, X]`.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, version
of 2 March 2022, §3.2, Definition 4 and Example 4(a), explicit Euler case. -/
theorem explicitEuler_isZeroStable (hx : x₀ ≤ X)
    (hc : ContinuousOn (Function.uncurry f) (Set.Icc x₀ X ×ˢ Set.univ)) {L : NNReal}
    (hf : ∀ x ∈ Set.Icc x₀ X, LipschitzWith L (f x)) :
    IsZeroStable (k := 1) (by decide) ![-1, 1] ![1, 0]
      (by norm_num [Fin.last]) (Or.inl (by norm_num)) f x₀ X := by
  refine ⟨hx, hc, L, ⟨Real.exp (L * (X - x₀)), (Real.exp_pos _).le⟩, 1, hf,
    zero_lt_one, by norm_num [Fin.last], ?_⟩
  exact fun _ _ _ _ _ _ hy hz n hn ↦ explicitEuler_abs_sub_le hf hy hz n hn

end MathlibExt.Analysis.Numerical.LinearMultistep
