/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Minimizers of a linear term plus a saturating term on an interval

For real `a` and `b`, let `f(u) = a u + b u / (1 + u)`: a linear term plus a multiple of the
saturating (Michaelis–Menten) map `u ↦ u / (1 + u)`. For `a > 0` and `M ≥ 0`, the minimizers of
`f` on `[0, M]` come in three regimes, according to the position of `b` relative to the
thresholds `-a` and `-a (1 + M)²`:

* if `b ≥ -a`, then `f` is strictly increasing on `[0, ∞)` and `0` is the minimizer;
* if `b ≤ -a (1 + M)²`, then `f` is strictly decreasing on `[0, M]` and `M` is the minimizer;
* if `-a (1 + M)² < b < -a`, then the minimizer is the stationary point `-1 + √(-b / a)`, which
  lies in `(0, M)`, and `f'' > 0` on `(-1, ∞)`.

In every regime this minimizer, `Real.saturatingArgmin a b M`, is also the unique local minimizer
of `f` on `[0, M]`; it equals `min M (max 0 (-1 + √(-b / a)))`, with `√x = 0` for `x ≤ 0`, and it
depends continuously on `b`. Kidane, Motayed and Wang state the three regimes as the pointwise
minimization of the Hamiltonian in each control channel of an optimal control problem whose dose
acts through the saturating map and is penalized linearly (Section 3, Proposition 1 and (7) of
the reference).

## Main definitions

* `Real.saturatingArgmin a b M`: the three-regime minimizer.

## Main results

* `isMinOn_Icc_iff_of_strictAntiOn_of_strictMonoOn`,
  `isLocalMinOn_Icc_iff_of_strictAntiOn_of_strictMonoOn`: a function strictly decreasing on
  `[a, b]` and strictly increasing on `[b, c]` has `b` as its unique minimizer and its unique
  local minimizer on `[a, c]`.
* `Real.isMinOn_saturating_iff`, `Real.isLocalMinOn_saturating_iff`: the minimizers and the local
  minimizers of `f` on `[0, M]`.
* `Real.deriv_saturating`, `Real.deriv_deriv_saturating`: `f'(u) = a + b / (1 + u)²` and
  `f''(u) = -2 b / (1 + u)³` for `u ≠ -1`.
* `Real.strictConvexOn_saturating_iff`: for `M > 0`, `f` is strictly convex on `[0, M]` exactly
  when `b < 0`.
* `Real.saturatingArgmin_interior`: in the interior regime the minimizer is
  `-1 + √(-b / a) ∈ (0, M)`, where `f'` vanishes, and `f'' > 0` on `(-1, ∞)`.
* `Real.saturatingArgmin_eq_min_max`, `Real.continuous_saturatingArgmin`: the projection formula
  and the continuity in `b`.
* `Real.isMinOn_const_mul_Icc_iff`: for comparison, the minimizers of a linear function `c u` on
  `[0, M]`: `0` if `c > 0`, `M` if `c < 0`, and every point of `[0, M]` if `c = 0`.

## References

* B. S. Kidane, M. S. H. Motayed and S. Wang, "Optimal chemo–immunotherapy scheduling: A hybrid
  QPSO–SQP approach with Michaelis–Menten pharmacodynamics", Discrete Contin. Dyn. Syst. Ser. B
  38 (2026), 280–302, Section 3 and Proposition 1, <https://doi.org/10.3934/dcdsb.2026072>.
-/

@[expose] public section

open Set Filter Topology

section TurningPoint

variable {α β : Type*} [LinearOrder α] [Preorder β] {f : α → β} {a b c x : α}

/-- **Unique minimizer at a turning point.** Let `f` map a linearly ordered type to a preordered
type, let `a ≤ b ≤ c`, and let `f` be strictly decreasing on `[a, b]` and strictly increasing on
`[b, c]`. Then a point `x ∈ [a, c]` minimizes `f` on `[a, c]` exactly when `x = b`. -/
theorem isMinOn_Icc_iff_of_strictAntiOn_of_strictMonoOn (hab : a ≤ b) (hbc : b ≤ c)
    (h₀ : StrictAntiOn f (Icc a b)) (h₁ : StrictMonoOn f (Icc b c)) (hx : x ∈ Icc a c) :
    IsMinOn f (Icc a c) x ↔ x = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isMinOn_Icc_of_anti_mono h₀.antitoneOn h₁.monotoneOn⟩
  have hb : f x ≤ f b := isMinOn_iff.1 h b ⟨hab, hbc⟩
  rcases lt_trichotomy x b with hxb | hxb | hbx
  · exact absurd ((h₀ ⟨hx.1, hxb.le⟩ ⟨hab, le_rfl⟩ hxb).trans_le hb) (lt_irrefl _)
  · exact hxb
  · exact absurd ((h₁ ⟨le_rfl, hbc⟩ ⟨hbx.le, hx.2⟩ hbx).trans_le hb) (lt_irrefl _)

variable [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]

/-- **Unique local minimizer at a turning point.** Let `f` map a densely and linearly ordered type
with the order topology to a preordered type, let `a ≤ b ≤ c`, and let `f` be strictly decreasing
on `[a, b]` and strictly increasing on `[b, c]`. Then a point `x ∈ [a, c]` is a local minimizer
of `f` on `[a, c]` exactly when `x = b`. -/
theorem isLocalMinOn_Icc_iff_of_strictAntiOn_of_strictMonoOn (hab : a ≤ b) (hbc : b ≤ c)
    (h₀ : StrictAntiOn f (Icc a b)) (h₁ : StrictMonoOn f (Icc b c)) (hx : x ∈ Icc a c) :
    IsLocalMinOn f (Icc a c) x ↔ x = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ (isMinOn_Icc_of_anti_mono h₀.antitoneOn
    h₁.monotoneOn).isLocalMinOn⟩
  rcases lt_trichotomy x b with hxb | hxb | hbx
  · -- the points just right of `x` lie in `[a, b]`, where `f` takes smaller values
    have hsub : Ioo x b ⊆ Icc a c := fun y hy ↦ ⟨hx.1.trans hy.1.le, hy.2.le.trans hbc⟩
    have := left_nhdsWithin_Ioo_neBot hxb
    obtain ⟨y, hfy, hy⟩ :=
      ((h.filter_mono (nhdsWithin_mono x hsub)).and self_mem_nhdsWithin).exists
    exact absurd ((h₀ ⟨hx.1, hxb.le⟩ ⟨hx.1.trans hy.1.le, hy.2.le⟩ hy.1).trans_le hfy)
      (lt_irrefl _)
  · exact hxb
  · -- the points just left of `x` lie in `[b, c]`, where `f` takes smaller values
    have hsub : Ioo b x ⊆ Icc a c := fun y hy ↦ ⟨hab.trans hy.1.le, hy.2.le.trans hx.2⟩
    have := right_nhdsWithin_Ioo_neBot hbx
    obtain ⟨y, hfy, hy⟩ :=
      ((h.filter_mono (nhdsWithin_mono x hsub)).and self_mem_nhdsWithin).exists
    exact absurd ((h₁ ⟨hy.1.le, hy.2.le.trans hx.2⟩ ⟨hbx.le, hx.2⟩ hy.2).trans_le hfy)
      (lt_irrefl _)

end TurningPoint

namespace Real

/-- **Three-regime minimizer.** For real `a`, `b` and `M`: `0` if `b ≥ -a`; otherwise `M` if
`b ≤ -a (1 + M)²`; otherwise `-1 + √(-b / a)`. For `a > 0` and `M ≥ 0` it is the unique
minimizer of `u ↦ a u + b u / (1 + u)` on `[0, M]` (`Real.isMinOn_saturating_iff`). -/
noncomputable def saturatingArgmin (a b M : ℝ) : ℝ :=
  if -a ≤ b then 0 else if b ≤ -a * (1 + M) ^ 2 then M else -1 + √(-b / a)

variable {a b c M u : ℝ}

-- In the regime `b ≥ -a`, `saturatingArgmin a b M = 0`.
theorem saturatingArgmin_of_neg_le (h : -a ≤ b) : saturatingArgmin a b M = 0 :=
  ite_eq_left h

-- For `a > 0` and `M ≥ 0`, in the regime `b ≤ -a (1 + M)²`, `saturatingArgmin a b M = M`.
theorem saturatingArgmin_of_le (ha : 0 < a) (hM : 0 ≤ M) (h : b ≤ -a * (1 + M) ^ 2) :
    saturatingArgmin a b M = M := by
  unfold saturatingArgmin
  split_ifs with h'
  · -- both thresholds hold only for `M = 0`
    have h₃ : (1 + M) ^ 2 ≤ 1 := le_of_mul_le_mul_left (by linarith) ha
    nlinarith [sq_nonneg M]
  · rfl

-- In the interior regime `-a (1 + M)² < b < -a`, `saturatingArgmin a b M = -1 + √(-b / a)`.
theorem saturatingArgmin_of_lt_of_lt (h₁ : -a * (1 + M) ^ 2 < b) (h₂ : b < -a) :
    saturatingArgmin a b M = -1 + √(-b / a) := by
  rw [saturatingArgmin, ite_eq_right (not_le.2 h₂), ite_eq_right (not_le.2 h₁)]

-- For `a > 0` and `M ≥ 0`, in the interior regime, `m = -1 + √(-b / a)` lies in `(0, M)` and
-- `b = -a (1 + m)²`.
private theorem interior_facts (ha : 0 < a) (hM : 0 ≤ M) (h₁ : -a * (1 + M) ^ 2 < b) (h₂ : b < -a) :
    0 < -1 + √(-b / a) ∧ -1 + √(-b / a) < M ∧ b = -a * (1 + (-1 + √(-b / a))) ^ 2 := by
  have hgt : 1 < -b / a := by rw [lt_div_iff₀ ha]; linarith
  have hlt : -b / a < (1 + M) ^ 2 := by rw [div_lt_iff₀ ha]; linarith
  have hs₁ : 1 < √(-b / a) := (Real.lt_sqrt zero_le_one).2 (by simpa using hgt)
  have hs₂ : √(-b / a) < 1 + M := (Real.sqrt_lt' (by linarith)).2 hlt
  refine ⟨by linarith, by linarith, ?_⟩
  rw [show 1 + (-1 + √(-b / a)) = √(-b / a) by ring, Real.sq_sqrt (by linarith)]
  field_simp

-- `f u' - f u = (u' - u) (a (1 + u) (1 + u') + b) / ((1 + u) (1 + u'))` for `u, u' ≠ -1`.
theorem saturating_sub_saturating (a b : ℝ) {u u' : ℝ} (hu : 1 + u ≠ 0) (hu' : 1 + u' ≠ 0) :
    a * u' + b * (u' / (1 + u')) - (a * u + b * (u / (1 + u))) =
      (u' - u) * (a * ((1 + u) * (1 + u')) + b) / ((1 + u) * (1 + u')) := by
  field_simp
  ring

-- If `a > 0` and `b ≤ -a (1 + m)²`, then `f` is strictly decreasing on `[0, m]`.
theorem strictAntiOn_saturating {m : ℝ} (ha : 0 < a) (hb : b ≤ -a * (1 + m) ^ 2) :
    StrictAntiOn (fun u ↦ a * u + b * (u / (1 + u))) (Icc 0 m) := by
  intro u hu u' hu' huu'
  have h₁ : 0 < 1 + u := by linarith [hu.1]
  have h₂ : 0 < 1 + u' := by linarith [hu.1]
  have hprod : (1 + u) * (1 + u') < (1 + m) ^ 2 := by nlinarith [hu'.2]
  have hneg : a * ((1 + u) * (1 + u')) + b < 0 := by nlinarith
  have key := saturating_sub_saturating a b h₁.ne' h₂.ne'
  have : (u' - u) * (a * ((1 + u) * (1 + u')) + b) / ((1 + u) * (1 + u')) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.2 huu') hneg) (mul_pos h₁ h₂)
  simp only
  linarith

-- If `a > 0`, `m ≥ 0` and `-a (1 + m)² ≤ b`, then `f` is strictly increasing on `[m, ∞)`.
theorem strictMonoOn_saturating {m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hb : -a * (1 + m) ^ 2 ≤ b) :
    StrictMonoOn (fun u ↦ a * u + b * (u / (1 + u))) (Ici m) := by
  intro u hu u' hu' huu'
  simp only [mem_Ici] at hu hu'
  have h₁ : 0 < 1 + u := by linarith
  have h₂ : 0 < 1 + u' := by linarith
  have hprod : (1 + m) ^ 2 < (1 + u) * (1 + u') := by nlinarith
  have hpos : 0 < a * ((1 + u) * (1 + u')) + b := by nlinarith
  have key := saturating_sub_saturating a b h₁.ne' h₂.ne'
  have : 0 < (u' - u) * (a * ((1 + u) * (1 + u')) + b) / ((1 + u) * (1 + u')) :=
    div_pos (mul_pos (sub_pos.2 huu') hpos) (mul_pos h₁ h₂)
  simp only
  linarith

-- For `a > 0` and `M ≥ 0`, `saturatingArgmin a b M` lies in `[0, M]`.
theorem saturatingArgmin_mem_Icc (ha : 0 < a) (hM : 0 ≤ M) : saturatingArgmin a b M ∈ Icc 0 M := by
  by_cases h₂ : -a ≤ b
  · rw [saturatingArgmin_of_neg_le h₂]
    exact ⟨le_rfl, hM⟩
  by_cases h₁ : b ≤ -a * (1 + M) ^ 2
  · rw [saturatingArgmin_of_le ha hM h₁]
    exact ⟨hM, le_rfl⟩
  push Not at h₁ h₂
  obtain ⟨hpos, hlt, -⟩ := interior_facts ha hM h₁ h₂
  rw [saturatingArgmin_of_lt_of_lt h₁ h₂]
  exact ⟨hpos.le, hlt.le⟩

-- For `a > 0` and `M ≥ 0`, `f` is strictly decreasing on `[0, saturatingArgmin a b M]`.
theorem strictAntiOn_saturating_argmin (ha : 0 < a) (hM : 0 ≤ M) :
    StrictAntiOn (fun u ↦ a * u + b * (u / (1 + u))) (Icc 0 (saturatingArgmin a b M)) := by
  by_cases h₂ : -a ≤ b
  · rw [saturatingArgmin_of_neg_le h₂, Icc_self]
    exact subsingleton_singleton.strictAntiOn _
  by_cases h₁ : b ≤ -a * (1 + M) ^ 2
  · rw [saturatingArgmin_of_le ha hM h₁]
    exact strictAntiOn_saturating ha h₁
  push Not at h₁ h₂
  obtain ⟨-, -, hb⟩ := interior_facts ha hM h₁ h₂
  rw [saturatingArgmin_of_lt_of_lt h₁ h₂]
  exact strictAntiOn_saturating ha hb.le

-- For `a > 0` and `M ≥ 0`, `f` is strictly increasing on `[saturatingArgmin a b M, M]`.
theorem strictMonoOn_saturating_argmin (ha : 0 < a) (hM : 0 ≤ M) :
    StrictMonoOn (fun u ↦ a * u + b * (u / (1 + u))) (Icc (saturatingArgmin a b M) M) := by
  by_cases h₂ : -a ≤ b
  · rw [saturatingArgmin_of_neg_le h₂]
    exact (strictMonoOn_saturating ha le_rfl (by simpa using h₂)).mono Icc_subset_Ici_self
  by_cases h₁ : b ≤ -a * (1 + M) ^ 2
  · rw [saturatingArgmin_of_le ha hM h₁, Icc_self]
    exact subsingleton_singleton.strictMonoOn _
  push Not at h₁ h₂
  obtain ⟨hpos, -, hb⟩ := interior_facts ha hM h₁ h₂
  rw [saturatingArgmin_of_lt_of_lt h₁ h₂]
  exact (strictMonoOn_saturating ha hpos.le hb.ge).mono Icc_subset_Ici_self

/-- **Minimizers of a linear term plus a saturating term.** Let `a > 0` and `M ≥ 0`. A point
`u ∈ [0, M]` minimizes `u ↦ a u + b u / (1 + u)` on `[0, M]` exactly when
`u = saturatingArgmin a b M`: that is, `u = 0` if `b ≥ -a`, `u = M` if `b ≤ -a (1 + M)²`, and
`u = -1 + √(-b / a)` if `-a (1 + M)² < b < -a`. -/
theorem isMinOn_saturating_iff (ha : 0 < a) (hM : 0 ≤ M) (hu : u ∈ Icc 0 M) :
    IsMinOn (fun u ↦ a * u + b * (u / (1 + u))) (Icc 0 M) u ↔ u = saturatingArgmin a b M :=
  isMinOn_Icc_iff_of_strictAntiOn_of_strictMonoOn (saturatingArgmin_mem_Icc ha hM).1
    (saturatingArgmin_mem_Icc ha hM).2 (strictAntiOn_saturating_argmin ha hM)
    (strictMonoOn_saturating_argmin ha hM) hu

/-- **Local minimizers of a linear term plus a saturating term.** Let `a > 0` and `M ≥ 0`. A point
`u ∈ [0, M]` is a local minimizer of `u ↦ a u + b u / (1 + u)` on `[0, M]` exactly when
`u = saturatingArgmin a b M`. -/
theorem isLocalMinOn_saturating_iff (ha : 0 < a) (hM : 0 ≤ M) (hu : u ∈ Icc 0 M) :
    IsLocalMinOn (fun u ↦ a * u + b * (u / (1 + u))) (Icc 0 M) u ↔
      u = saturatingArgmin a b M :=
  isLocalMinOn_Icc_iff_of_strictAntiOn_of_strictMonoOn (saturatingArgmin_mem_Icc ha hM).1
    (saturatingArgmin_mem_Icc ha hM).2 (strictAntiOn_saturating_argmin ha hM)
    (strictMonoOn_saturating_argmin ha hM) hu

-- The derivative of `f` at `u ≠ -1`.
theorem hasDerivAt_saturating (a b : ℝ) (hu : 1 + u ≠ 0) :
    HasDerivAt (fun u ↦ a * u + b * (u / (1 + u))) (a + b / (1 + u) ^ 2) u := by
  have h₁ : HasDerivAt (fun u : ℝ ↦ u / (1 + u)) (1 / (1 + u) ^ 2) u := by
    convert (hasDerivAt_id' u).fun_div ((hasDerivAt_id' u).const_add 1) hu using 1
    field_simp
    ring
  convert ((hasDerivAt_id' u).const_mul a).add (h₁.const_mul b) using 1
  field_simp

/-- **First derivative.** For real `a`, `b` and `u ≠ -1`, the derivative of
`u ↦ a u + b u / (1 + u)` at `u` is `a + b / (1 + u)²`. -/
theorem deriv_saturating (a b : ℝ) (hu : 1 + u ≠ 0) :
    deriv (fun u ↦ a * u + b * (u / (1 + u))) u = a + b / (1 + u) ^ 2 :=
  (hasDerivAt_saturating a b hu).deriv

/-- **Second derivative.** For real `a`, `b` and `u ≠ -1`, the second derivative of
`u ↦ a u + b u / (1 + u)` at `u` is `-2 b / (1 + u)³`. -/
theorem deriv_deriv_saturating (a b : ℝ) (hu : 1 + u ≠ 0) :
    deriv (deriv fun u ↦ a * u + b * (u / (1 + u))) u = -2 * b / (1 + u) ^ 3 := by
  have hev : (deriv fun u ↦ a * u + b * (u / (1 + u))) =ᶠ[𝓝 u]
      fun u ↦ a + b / (1 + u) ^ 2 := by
    filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually_ne hu] with y hy
    exact deriv_saturating a b hy
  rw [hev.deriv_eq]
  have h₂ : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ 2) (2 * (1 + u)) u := by
    convert ((hasDerivAt_id' u).const_add 1).fun_pow 2 using 1
    ring
  have h₃ := ((hasDerivAt_const u b).fun_div h₂ (pow_ne_zero 2 hu)).const_add a
  rw [h₃.deriv]
  field_simp
  ring

-- Stationarity: for `a ≠ 0` and `u ≠ -1`, `f'(u) = 0` exactly when `(1 + u)² = -b / a`.
theorem deriv_saturating_eq_zero_iff (ha : a ≠ 0) (hu : 1 + u ≠ 0) :
    deriv (fun u ↦ a * u + b * (u / (1 + u))) u = 0 ↔ (1 + u) ^ 2 = -b / a := by
  rw [deriv_saturating a b hu, eq_div_iff ha]
  have h2 : (1 + u) ^ 2 ≠ 0 := pow_ne_zero 2 hu
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    field_simp
    linarith

-- For `b < 0`, the second derivative is positive on `(-1, ∞)`.
theorem deriv_deriv_saturating_pos (hb : b < 0) (hu : -1 < u) :
    0 < deriv (deriv fun u ↦ a * u + b * (u / (1 + u))) u := by
  rw [deriv_deriv_saturating a b (by linarith)]
  have : 0 < (1 + u) ^ 3 := pow_pos (by linarith) 3
  exact div_pos (by linarith) this

/-- **Interior regime.** Let `a > 0`, `M ≥ 0` and `-a (1 + M)² < b < -a`. Then
`saturatingArgmin a b M = -1 + √(-b / a)`, this point lies in `(0, M)`, the derivative of
`u ↦ a u + b u / (1 + u)` vanishes there, and its second derivative is positive at every
`u > -1`, in particular there (in the reference, the strict Legendre condition). -/
theorem saturatingArgmin_interior (ha : 0 < a) (hM : 0 ≤ M) (h₁ : -a * (1 + M) ^ 2 < b)
    (h₂ : b < -a) :
    saturatingArgmin a b M = -1 + √(-b / a) ∧ saturatingArgmin a b M ∈ Ioo 0 M ∧
      deriv (fun u ↦ a * u + b * (u / (1 + u))) (saturatingArgmin a b M) = 0 ∧
      ∀ u, -1 < u → 0 < deriv (deriv fun u ↦ a * u + b * (u / (1 + u))) u := by
  obtain ⟨hpos, hlt, -⟩ := interior_facts ha hM h₁ h₂
  have heq : saturatingArgmin a b M = -1 + √(-b / a) := saturatingArgmin_of_lt_of_lt h₁ h₂
  rw [heq]
  refine ⟨rfl, ⟨hpos, hlt⟩, ?_, fun u hu ↦ deriv_deriv_saturating_pos (by linarith) hu⟩
  rw [deriv_saturating_eq_zero_iff ha.ne' (by linarith),
    show 1 + (-1 + √(-b / a)) = √(-b / a) by ring, Real.sq_sqrt]
  exact div_nonneg (by linarith) ha.le

/-- **Strict convexity.** Let `M > 0`. Then `u ↦ a u + b u / (1 + u)` is strictly convex on
`[0, M]` exactly when `b < 0`. -/
theorem strictConvexOn_saturating_iff (hM : 0 < M) :
    StrictConvexOn ℝ (Icc 0 M) (fun u ↦ a * u + b * (u / (1 + u))) ↔ b < 0 := by
  constructor
  · intro h
    have hmid := h.2 (left_mem_Icc.2 hM.le) (right_mem_Icc.2 hM.le) hM.ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add, zero_div] at hmid
    have key : a * (1 / 2 * M) + b * (1 / 2 * M / (1 + 1 / 2 * M)) -
        (1 / 2 * (a * 0 + b * 0) + 1 / 2 * (a * M + b * (M / (1 + M)))) =
          b * M ^ 2 / (2 * (1 + M) * (2 + M)) := by
      field_simp
      ring
    have hden : 0 < 2 * (1 + M) * (2 + M) := by positivity
    by_contra hb
    push Not at hb
    have : 0 ≤ b * M ^ 2 / (2 * (1 + M) * (2 + M)) := by positivity
    simp only [mul_zero, add_zero] at key
    linarith
  · intro hb
    refine strictConvexOn_of_deriv2_pos (convex_Icc 0 M)
      (fun x hx ↦ (hasDerivAt_saturating a b (by linarith [hx.1] :
        (1 : ℝ) + x ≠ 0)).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact deriv_deriv_saturating_pos hb (by linarith [hx.1])

/-- **Projection formula.** For `a > 0` and `M ≥ 0`, the three-regime minimizer is the projection
of `-1 + √(-b / a)` onto `[0, M]`: `saturatingArgmin a b M = min M (max 0 (-1 + √(-b / a)))`,
where, as for `Real.sqrt`, `√x = 0` for `x ≤ 0`. -/
theorem saturatingArgmin_eq_min_max (ha : 0 < a) (hM : 0 ≤ M) :
    saturatingArgmin a b M = min M (max 0 (-1 + √(-b / a))) := by
  by_cases h₂ : -a ≤ b
  · rw [saturatingArgmin_of_neg_le h₂]
    have : √(-b / a) ≤ 1 := by
      rw [Real.sqrt_le_one]
      rw [div_le_one ha]
      linarith
    rw [max_eq_left (by linarith), min_eq_right hM]
  by_cases h₁ : b ≤ -a * (1 + M) ^ 2
  · rw [saturatingArgmin_of_le ha hM h₁]
    have : 1 + M ≤ √(-b / a) := by
      rw [Real.le_sqrt (by linarith) (div_nonneg (by nlinarith) ha.le), le_div_iff₀ ha]
      linarith
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  push Not at h₁ h₂
  obtain ⟨hpos, hlt, -⟩ := interior_facts ha hM h₁ h₂
  rw [saturatingArgmin_of_lt_of_lt h₁ h₂, max_eq_right hpos.le, min_eq_right hlt.le]

/-- **Continuity in $b$.** For $a > 0$ and $M \ge 0$, the three-regime minimizer
`saturatingArgmin a b M` depends continuously on $b$. -/
theorem continuous_saturatingArgmin (ha : 0 < a) (hM : 0 ≤ M) :
    Continuous fun b ↦ saturatingArgmin a b M := by
  simp_rw [saturatingArgmin_eq_min_max ha hM]
  fun_prop

/-- **Minimizers of a linear function.** Let `u ∈ [0, M]`. Then `u` minimizes `u ↦ c u` on
`[0, M]` exactly when `u = 0` if `c > 0` and `u = M` if `c < 0`; for `c = 0` every point of
`[0, M]` does. -/
theorem isMinOn_const_mul_Icc_iff (hu : u ∈ Icc 0 M) :
    IsMinOn (fun u ↦ c * u) (Icc 0 M) u ↔ (0 < c → u = 0) ∧ (c < 0 → u = M) := by
  have hM : 0 ≤ M := hu.1.trans hu.2
  rw [isMinOn_iff]
  constructor
  · intro h
    refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · have h0 : c * u ≤ c * 0 := h 0 ⟨le_rfl, hM⟩
      exact le_antisymm (by nlinarith) hu.1
    · have hM' : c * u ≤ c * M := h M ⟨hM, le_rfl⟩
      exact le_antisymm hu.2 (by nlinarith)
  · rintro ⟨h₀, h₁⟩ x hx
    rcases lt_trichotomy c 0 with hc | hc | hc
    · rw [h₁ hc]
      nlinarith [hx.2]
    · simp [hc]
    · rw [h₀ hc]
      nlinarith [hx.1]

end Real
