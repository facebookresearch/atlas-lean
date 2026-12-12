/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Equal-mortality delayed stem-cell dynamics

The autonomous state is `(S,N)`, total and resting populations. Nonnegativity
of this pair alone is not the history compatibility condition for `P=S−N`.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Section 2, Eqs. (1)–(9).
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Domains.Biology.Dynamics.DelayedStemCells

/-- The source's positive, strictly decreasing recruitment function on the
nonnegative axis, with zero limit at infinity. Off the axis it is an ambient
representative; the model never needs to evaluate it there.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Section 2. -/
structure Recruitment where
  beta : ℝ → ℝ
  continuousOn : ContinuousOn beta (Ici 0)
  positive : ∀ x ≥ 0, 0 < beta x
  decreasing : StrictAntiOn beta (Ici 0)
  vanishes : Tendsto beta atTop (𝓝 0)

/-- Survival through the proliferating phase, with common death rate `d`.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (1)–(4). -/
noncomputable def survival (d delay : ℝ) : ℝ := Real.exp (-(d * delay))

/-- The survival multiplier in the steady-state equation, after subtracting
one resting cell lost to recruitment.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (7)–(8). -/
noncomputable def gain (d delay : ℝ) : ℝ := 2 * survival d delay - 1

/-- The pair of derivatives at a present and a delayed state. The delayed
birth flux appears once for total cells and twice for resting cells.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (3)–(4). -/
noncomputable def drift (q : Recruitment) (d delay : ℝ) (u v : ℝ × ℝ) : ℝ × ℝ :=
  let flux := survival d delay * q.beta v.1 * v.2
  (-d * u.1 + flux, -d * u.2 - q.beta u.1 * u.2 + 2 * flux)

/-- A classical nonnegative solution on the history interval and the future.
At time zero the derivative is from the right; the history need not be
classically differentiable or satisfy the differential equations.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Lemma 2.1, Eqs. (3)–(4). -/
structure Solves (q : Recruitment) (d delay : ℝ) (u : ℝ → ℝ × ℝ) : Prop where
  continuousOn : ContinuousOn u (Ici (-delay))
  nonnegative : ∀ t ≥ -delay, 0 ≤ (u t).1 ∧ 0 ≤ (u t).2
  equation : ∀ t ≥ 0, HasDerivWithinAt u (drift q d delay (u t) (u (t - delay))) (Ici 0) t

/-- A nonnegative stationary solution of the two-compartment equations.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (5)–(6). -/
def Equilibrium (q : Recruitment) (d delay : ℝ) (u : ℝ × ℝ) : Prop :=
  0 ≤ u.1 ∧ 0 ≤ u.2 ∧ drift q d delay u u = (0, 0)

/-- Extinction is always an equilibrium.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Proposition 2.1. -/
theorem equilibrium_zero (q : Recruitment) (d delay : ℝ) : Equilibrium q d delay (0, 0) := by
  simp [Equilibrium, drift]

/-- Every nonzero nonnegative equilibrium has a positive total, satisfies
the scalar recruitment equation, and has the stated resting population.

Derived here from the two stationary balances, using positive survival.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Proposition 2.1. -/
theorem equilibrium_iff (q : Recruitment) (d delay : ℝ) (hd : 0 < d) (u : ℝ × ℝ) :
    Equilibrium q d delay u ↔ u = (0, 0) ∨
      (0 < u.1 ∧ gain d delay * q.beta u.1 = d ∧
        u.2 = gain d delay / survival d delay * u.1) := by
  have hsur : 0 < survival d delay := Real.exp_pos _
  constructor
  · rintro ⟨hs, hn, h⟩
    have eS := congrArg Prod.fst h
    have eN := congrArg Prod.snd h
    simp only [drift] at eS eN
    by_cases hzero : u.2 = 0
    · rw [hzero, mul_zero, add_zero] at eS
      have hS : u.1 = 0 := (mul_eq_zero.mp eS).resolve_left (neg_ne_zero.mpr hd.ne')
      exact Or.inl (Prod.ext hS hzero)
    · have bp := q.positive u.1 hs
      have hN : 0 < u.2 := hn.lt_of_ne (Ne.symm hzero)
      have hfac : (gain d delay * q.beta u.1 - d) * u.2 = 0 := by
        unfold gain
        linarith only [eN]
      have he : gain d delay * q.beta u.1 = d :=
        sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hzero)
      have hS : 0 < u.1 := by
        by_contra! hS
        have hz : u.1 = 0 := le_antisymm hS hs
        rw [hz, mul_zero, zero_add] at eS
        exact (mul_pos (mul_pos hsur (q.positive 0 le_rfl)) hN).ne' eS
      refine Or.inr ⟨hS, he, ?_⟩
      have hh : survival d delay * u.2 = gain d delay * u.1 := by
        apply mul_left_cancel₀ bp.ne'
        calc q.beta u.1 * (survival d delay * u.2) = d * u.1 := by linarith only [eS]
          _ = q.beta u.1 * (gain d delay * u.1) := by linear_combination -u.1 * he
      rw [div_mul_eq_mul_div, eq_div_iff hsur.ne', mul_comm]; exact hh
  · rintro (rfl | ⟨hS, he, hN⟩)
    · exact equilibrium_zero q d delay
    have hp := q.positive u.1 hS.le
    have hg : 0 < gain d delay := pos_of_mul_pos_left (by rw [he]; exact hd) hp.le
    have hn : 0 ≤ u.2 := by rw [hN]; positivity
    have hSN : d * u.1 = survival d delay * q.beta u.1 * u.2 := by
      rw [hN]
      calc d * u.1 = gain d delay * q.beta u.1 * u.1 := by rw [he]
           _ = _ := by field_simp [hsur.ne']
    refine ⟨hS.le, hn, Prod.ext ?_ ?_⟩
    · change -d * u.1 + survival d delay * q.beta u.1 * u.2 = 0
      linarith only [hSN]
    · change -d * u.2 - q.beta u.1 * u.2 + 2 * (survival d delay * q.beta u.1 * u.2) = 0
      calc _ = (gain d delay * q.beta u.1 - d) * u.2 := by unfold gain; ring
           _ = 0 := by rw [he, sub_self, zero_mul]

/-- The strictly positive total equilibrium exists uniquely exactly above
the low-density recruitment threshold. This uses continuity and the zero
limit, not differentiability or a totalized inverse at the endpoint.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Proposition 2.1. -/
theorem positive_total_iff (q : Recruitment) (d delay : ℝ) (hd : 0 < d) :
    (∃! s : ℝ, 0 < s ∧ gain d delay * q.beta s = d) ↔ d < gain d delay * q.beta 0 := by
  let k := gain d delay
  constructor
  · rintro ⟨s, ⟨hs, he⟩, _⟩
    have hk : 0 < k := pos_of_mul_pos_left (by rw [he]; exact hd) (q.positive s hs.le).le
    exact he.symm.trans_lt (mul_lt_mul_of_pos_left (q.decreasing (by simp) hs.le hs) hk)
  · intro h
    have hk : 0 < k := pos_of_mul_pos_left (hd.trans h) (q.positive 0 le_rfl).le
    have ht : 0 < d / k := div_pos hd hk
    have hhi : d / k < q.beta 0 := (div_lt_iff₀ hk).2 (by simpa [k, mul_comm] using h)
    obtain ⟨M, hM⟩ := eventually_atTop.1 (q.vanishes.eventually_lt_const ht)
    let b := max M 1
    have hb : 0 ≤ b := zero_le_one.trans (le_max_right _ _)
    have he := intermediate_value_Icc' hb (q.continuousOn.mono (fun x hx => hx.1))
    obtain ⟨s, hs, hval⟩ := he (show d / k ∈ Icc (q.beta b) (q.beta 0) from
      ⟨(hM _ (le_max_left _ _)).le, hhi.le⟩)
    have hs' : 0 < s := hs.1.lt_of_ne (fun hz => hhi.ne (by simpa [hz.symm] using hval.symm))
    have hroot : k * q.beta s = d := by rw [hval, mul_div_cancel₀ _ hk.ne']
    refine ⟨s, ⟨hs', hroot⟩, ?_⟩
    rintro r ⟨hr, hR⟩
    exact q.decreasing.injOn hr.le hs'.le (mul_left_cancel₀ hk.ne' (hR.trans hroot.symm))

/-- The upper delay bound for existence of the positive equilibrium, used
with a strictly positive death rate and nonnegative delay.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eq. (9). -/
noncomputable def maxDelay (d b₀ : ℝ) : ℝ := Real.log (2 * b₀ / (d + b₀)) / d

/-- The low-density threshold is equivalent to the source's upper-delay
condition for nonnegative delays. No inverse recruitment function is used.

Derived here by taking the logarithm only of a strictly positive ratio.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (8)–(9). -/
theorem threshold_iff_delay {d b delay : ℝ} (hd : 0 < d) (hb : 0 < b) (ht : 0 ≤ delay) :
    d < gain d delay * b ↔ d < b ∧ delay < maxDelay d b := by
  have hpos : 0 < (d + b) / (2 * b) := by positivity
  have hmul : 0 < 2 * b := by positivity
  have he : Real.exp (-(d * delay)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le ht))
  have h1 : d < gain d delay * b ↔ (d + b) / (2 * b) < Real.exp (-(d * delay)) := by
    rw [div_lt_iff₀ hmul]
    unfold gain survival
    constructor <;> intro h <;> linarith
  have h2 : (d + b) / (2 * b) < Real.exp (-(d * delay)) ↔ delay < maxDelay d b := by
    calc (d + b) / (2 * b) < Real.exp (-(d * delay)) ↔
        Real.exp (Real.log ((d + b) / (2 * b))) < Real.exp (-(d * delay)) := by
          rw [Real.exp_log hpos]
      _ ↔ _ := by
        rw [Real.exp_lt_exp, maxDelay, lt_div_iff₀ hd]
        have hr : 2 * b / (d + b) = ((d + b) / (2 * b))⁻¹ := (inv_div _ _).symm
        rw [hr, Real.log_inv]
        constructor <;> intro h <;> linarith
  rw [h1, h2]
  exact ⟨fun hh => ⟨by
    have h := (h2.mpr hh).trans_le he
    have := (div_lt_iff₀ hmul).mp h
    linarith, hh⟩, And.right⟩

end Domains.Biology.Dynamics.DelayedStemCells
