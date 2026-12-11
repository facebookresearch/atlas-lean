/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Barrier, dissipation and continuation arguments on a half-line

Elementary tools for the long-time behaviour of solutions of differential equations on `[0, ∞)`.

## Main results

* `eventually_le_of_deriv_le`, `eventually_ge_of_deriv_ge`: if `f` is differentiable after a
  time `t₀` and `f' ≤ -c < 0` wherever `f ≥ L` (resp. `f' ≥ c > 0` wherever `f ≤ L`) after `t₀`,
  then eventually `f ≤ L` (resp. `L ≤ f`).
* `tendsto_zero_of_dissipation`: if an antitone function bounded below drops at a uniform rate
  on every interval where `g ≥ ε`, and `g ≥ 0` grows at most linearly, then `g → 0`.
* `hasDerivAt_extend`: a curve with derivatives within `[0, ∞)` on `[0, ∞)`, continued linearly
  to negative times, has two-sided derivatives on `[0, ∞)`.
* `pos_of_hasDerivWithinAt_eq_mul`: a solution of `ḋ = g(t) d` on `[0, ∞)` with `g` continuous
  there and `d 0 > 0` stays positive.
* `le_sub_of_deriv_le`, `norm_sub_le_of_deriv`: bounds on derivatives within `[0, ∞)` give a
  linear drop and a Lipschitz bound in time.

## References

* S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best
  response dynamics*, IEEE Transactions on Automatic Control 70 (2025), 6036–6049;
  arXiv:2401.15475 (version 3), Appendix B, Part 2 (the argument behind
  `tendsto_zero_of_dissipation`).
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace MathlibExt.Analysis.ODE.BarrierDissipation

/-- **A barrier bounds a function from above eventually.** Let `f f' : ℝ → ℝ`, `t₀ L : ℝ` and
`c > 0`. If `f` has derivative `f' t` at every `t > t₀`, and `f' t ≤ -c` at every `t > t₀` with
`L ≤ f t`, then `f t ≤ L` for all large `t`.

Source: derived here. -/
theorem eventually_le_of_deriv_le {f f' : ℝ → ℝ} {t₀ L c : ℝ} (hc : 0 < c)
    (hf : ∀ t, t₀ < t → HasDerivAt f (f' t) t)
    (hneg : ∀ t, t₀ < t → L ≤ f t → f' t ≤ -c) :
    ∀ᶠ t in atTop, f t ≤ L := by
  have hcont : ∀ a b, t₀ < a → ContinuousOn f (Icc a b) := fun a b ha τ hτ =>
    (hf τ (by linarith [hτ.1])).continuousAt.continuousWithinAt
  -- some time after `t₀` has `f < L`
  obtain ⟨t₁, ht₁, hft₁⟩ : ∃ t₁, t₀ < t₁ ∧ f t₁ < L := by
    by_contra hcon
    push Not at hcon
    set a := t₀ + 1
    have ha : t₀ < a := by linarith
    obtain ⟨b, hb⟩ := exists_gt (a + (f a - L + 1) / c)
    have hab : a ≤ b := by
      have : 0 ≤ (f a - L + 1) / c := div_nonneg (by linarith [hcon a ha]) hc.le
      linarith
    have := image_le_of_deriv_right_le_deriv_boundary (hcont a b ha)
      (fun τ hτ => (hf τ (by linarith [hτ.1])).hasDerivWithinAt)
      (B := fun τ => f a - c * (τ - a)) (B' := fun _ => -c) (by simp)
      (by fun_prop) (fun τ _ => by
        simpa using (((hasDerivAt_id τ).sub_const a).const_mul c).const_sub (f a)
          |>.hasDerivWithinAt)
      (fun τ hτ => hneg τ (by linarith [hτ.1]) (hcon τ (by linarith [hτ.1])))
      ⟨hab, le_rfl⟩
    have hfb := hcon b (by linarith)
    have : c * (b - a) > f a - L + 1 - 1 + 1 - 1 := by
      have := (div_lt_iff₀ hc).1 (show (f a - L + 1) / c < b - a by linarith)
      linarith
    nlinarith
  refine eventually_atTop.2 ⟨t₁, fun t ht => ?_⟩
  exact image_le_of_deriv_right_lt_deriv_boundary' (hcont t₁ t ht₁)
    (fun τ hτ => (hf τ (by linarith [hτ.1])).hasDerivWithinAt) (B := fun _ => L) (B' := fun _ => 0)
    hft₁.le continuousOn_const (fun τ _ => hasDerivWithinAt_const τ _ L)
    (fun τ hτ hfτ => by linarith [hneg τ (by linarith [hτ.1]) hfτ.ge]) ⟨ht, le_rfl⟩

/-- **A barrier bounds a function from below eventually.** Let `f f' : ℝ → ℝ`, `t₀ L : ℝ` and
`c > 0`. If `f` has derivative `f' t` at every `t > t₀`, and `c ≤ f' t` at every `t > t₀` with
`f t ≤ L`, then `L ≤ f t` for all large `t`.

Source: derived here. -/
theorem eventually_ge_of_deriv_ge {f f' : ℝ → ℝ} {t₀ L c : ℝ} (hc : 0 < c)
    (hf : ∀ t, t₀ < t → HasDerivAt f (f' t) t)
    (hpos : ∀ t, t₀ < t → f t ≤ L → c ≤ f' t) :
    ∀ᶠ t in atTop, L ≤ f t := by
  have := eventually_le_of_deriv_le (f := fun t => -f t) (f' := fun t => -f' t) (L := -L) hc
    (fun t ht => (hf t ht).neg) (fun t ht hft => by linarith [hpos t ht (by linarith)])
  filter_upwards [this] with t ht
  linarith

/-- **Dissipation at a uniform rate forces convergence to zero.** Let `W g : ℝ → ℝ` and
`t₀ M m : ℝ`. Suppose that on `[t₀, ∞)` the function `W` is antitone and bounded below by `m`,
`g ≥ 0`, `g t - g s ≤ M (t - s)` whenever `t₀ ≤ s ≤ t`, and for every `ε > 0` there is `δ > 0`
with `W t ≤ W s - δ (t - s)` whenever `t₀ ≤ s ≤ t` and `g ≥ ε` on `[s, t]`. Then `g t → 0` as
`t → ∞`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Appendix B,
Part 2, whose proof of the limit (31), equations (34)–(42), combines a uniform decrease of the
Lyapunov function on the set where the quantity exceeds `ε / 2` with a linear growth bound. The
general form stated here is not stated in the cited source. -/
theorem tendsto_zero_of_dissipation {W g : ℝ → ℝ} {t₀ M m : ℝ}
    (hW : AntitoneOn W (Ici t₀)) (hWm : ∀ t, t₀ ≤ t → m ≤ W t)
    (hg0 : ∀ t, t₀ ≤ t → 0 ≤ g t)
    (hgM : ∀ s t, t₀ ≤ s → s ≤ t → g t - g s ≤ M * (t - s))
    (hdis : ∀ ε > 0, ∃ δ > 0, ∀ s t, t₀ ≤ s → s ≤ t → (∀ τ ∈ Icc s t, ε ≤ g τ) →
      W t ≤ W s - δ * (t - s)) :
    Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, hdrop⟩ := hdis (ε / 2) (by linarith)
  set h : ℝ := ε / (2 * (|M| + 1)) with hh
  have hhpos : 0 < h := by positivity
  have hMh : |M| * h ≤ ε / 2 := by
    rw [hh]
    have : |M| * (ε / (2 * (|M| + 1))) = ε / 2 * (|M| / (|M| + 1)) := by field_simp
    rw [this]
    have : |M| / (|M| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  -- each late time with `g ≥ ε` ends an interval of length `h` on which `W` drops by `δ h`
  have hstep : ∀ T, t₀ ≤ T → ∃ T', T ≤ T' ∧ W T' ≤ W T - δ * h := by
    intro T hT
    obtain ⟨t, ht, hgt⟩ := hcon (T + h)
    rw [Real.dist_eq, sub_zero] at hgt
    have hgt' : ε ≤ g t := by
      have := hg0 t (by linarith)
      rwa [abs_of_nonneg this] at hgt
    have hint : ∀ τ ∈ Icc (t - h) t, ε / 2 ≤ g τ := by
      intro τ hτ
      have h1 := hgM τ t (by linarith [hτ.1]) hτ.2
      have h2 : M * (t - τ) ≤ |M| * h := by
        have : t - τ ≤ h := by linarith [hτ.1]
        calc M * (t - τ) ≤ |M| * (t - τ) := by
              gcongr; · linarith [hτ.2]
              · exact le_abs_self M
          _ ≤ |M| * h := by gcongr
      linarith
    have hd := hdrop (t - h) t (by linarith) (by linarith) hint
    have hmono : W (t - h) ≤ W T := hW (by simp only [mem_Ici]; linarith)
      (by simp only [mem_Ici]; linarith) (by linarith)
    refine ⟨t, by linarith, ?_⟩
    have : W t ≤ W (t - h) - δ * h := by
      have : t - (t - h) = h := by ring
      rw [this] at hd; exact hd
    linarith
  -- iterating, `W` would go below its lower bound
  have hiter : ∀ k : ℕ, ∃ T, t₀ ≤ T ∧ W T ≤ W t₀ - k * (δ * h) := by
    intro k
    induction k with
    | zero => exact ⟨t₀, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨T, hT, hWT⟩ := ih
      obtain ⟨T', hTT', hWT'⟩ := hstep T hT
      exact ⟨T', hT.trans hTT', by push_cast; linarith⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((W t₀ - m) / (δ * h))
  obtain ⟨T, hT, hWT⟩ := hiter k
  have := hWm T hT
  have hk' : W t₀ - m < k * (δ * h) := by
    rwa [div_lt_iff₀ (by positivity)] at hk
  linarith

/-- **Continuing a curve linearly to negative times.** Let `E` be a real normed space and
`X F : ℝ → E` such that `X` has derivative `F t` within `[0, ∞)` at every `t ≥ 0`. The curve
equal to `X s` for `s ≥ 0` and to `X 0 + s • F 0` for `s < 0` has the derivative `F t` at every
`t ≥ 0`.

Source: derived here. -/
theorem hasDerivAt_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X F : ℝ → E}
    (hX : ∀ t, 0 ≤ t → HasDerivWithinAt X (F t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => if 0 ≤ s then X s else X 0 + s • F 0) (F t) t := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    have h1 : HasDerivWithinAt (fun s => if 0 ≤ s then X s else X 0 + s • F 0) (F 0) (Ici 0) 0 :=
      (hX 0 le_rfl).congr (fun s hs => ite_eq_left hs) (ite_eq_left le_rfl)
    have hlin : HasDerivAt (fun s : ℝ => X 0 + s • F 0) (F 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (F 0)).const_add (X 0)
    have h2 : HasDerivWithinAt (fun s => if 0 ≤ s then X s else X 0 + s • F 0) (F 0) (Iic 0) 0 := by
      refine hlin.hasDerivWithinAt.congr (fun s hs => ?_) (by simp)
      by_cases h : 0 ≤ s
      · have : s = 0 := le_antisymm hs h
        subst this; simp
      · simp [h]
    have := h2.union h1
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  · refine ((hX t ht).hasDerivAt (Ici_mem_nhds hpos)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hpos] with s hs
    simp [hs.le]

/-- **Positive solutions of a scalar linear equation on a half-line.** Let `d g : ℝ → ℝ`, with `g`
continuous on `[0, ∞)` and `d` having derivative `g t * d t` within `[0, ∞)` at every `t ≥ 0`. If
`d 0 > 0`, then `d t > 0` for every `t ≥ 0`.

Source: derived here. -/
theorem pos_of_hasDerivWithinAt_eq_mul {d g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt d (g t * d t) (Ici 0) t) (h0 : 0 < d 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < d t := by
  have hcont : ContinuousOn d (Ici 0) := fun τ hτ => (hd τ hτ).continuousWithinAt
  have hne : ∀ τ, 0 ≤ τ → d τ ≠ 0 := by
    intro τ hτ hzero
    rcases hτ.eq_or_lt with h0' | h0'
    · subst h0'; exact h0.ne' hzero
    have hall := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul (I := Ioi 0) isPreconnected_Ioi
      (g := g) (d := d) (hg.mono Ioi_subset_Ici_self)
      (fun s hs => (hd s (le_of_lt hs)).hasDerivAt (Ici_mem_nhds hs)) h0' hzero
    -- then `d 0 = 0` by right continuity
    have hc : ContinuousWithinAt d (Ioi 0) 0 := (hcont 0 self_mem_Ici).mono Ioi_subset_Ici_self
    have hlim : Filter.Tendsto d (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => (hall s hs).symm)
    exact h0.ne' (tendsto_nhds_unique hc.tendsto hlim)
  by_contra hneg
  push Not at hneg
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht (hcont.mono Icc_subset_Ici_self) ⟨hneg, h0.le⟩
  exact hne s hs.1 hs0

/-- **A uniform bound on derivatives on the nonnegative half-line gives a linear drop.** Let
`f w : ℝ → ℝ` and `c s t : ℝ` with `0 ≤ s ≤ t`. If `f` has derivative `w τ` within `[0, ∞)` at every
`τ ≥ 0`, and `w τ ≤ -c` for `τ ∈ [s, t]`, then `f t ≤ f s - c (t - s)`.

Source: derived here (a case of Mathlib's `image_le_of_deriv_right_le_deriv_boundary`). -/
theorem le_sub_of_deriv_le {f w : ℝ → ℝ} {c s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hf : ∀ τ, 0 ≤ τ → HasDerivWithinAt f (w τ) (Ici 0) τ)
    (hb : ∀ τ ∈ Icc s t, w τ ≤ -c) :
    f t ≤ f s - c * (t - s) := by
  have hcont : ContinuousOn f (Icc s t) := fun τ hτ =>
    ((hf τ (hs.trans hτ.1)).continuousWithinAt).mono (fun _ hu => hs.trans hu.1)
  have := image_le_of_deriv_right_le_deriv_boundary (f := f) (f' := w) hcont
    (fun τ hτ => (hf τ (hs.trans hτ.1)).mono (Ici_subset_Ici.2 (hs.trans hτ.1)))
    (B := fun τ => f s - c * (τ - s)) (B' := fun _ => -c) (by simp)
    (by fun_prop) (fun τ _ => by
      simpa using ((hasDerivAt_id τ).sub_const s).const_mul c |>.const_sub (f s)
        |>.hasDerivWithinAt)
    (fun τ hτ => hb τ ⟨hτ.1, hτ.2.le⟩) ⟨hst, le_rfl⟩
  simpa using this

/-- **A bound on derivatives on the nonnegative half-line gives a Lipschitz bound in time.** Let `E`
be a real normed space, `f f' : ℝ → E` and `M s t : ℝ` with `0 ≤ s ≤ t`. If `f` has derivative
`f' τ` within `[0, ∞)` at every `τ ≥ 0`, and `‖f' τ‖ ≤ M` for `τ ≥ 0`, then
`‖f t - f s‖ ≤ M (t - s)`.

Source: derived here (a case of Mathlib's `norm_image_sub_le_of_norm_deriv_right_le_segment`). -/
theorem norm_sub_le_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {M s t : ℝ} (hf : ∀ τ, 0 ≤ τ → HasDerivWithinAt f (f' τ) (Ici 0) τ)
    (hM : ∀ τ, 0 ≤ τ → ‖f' τ‖ ≤ M) (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖f t - f s‖ ≤ M * (t - s) :=
  norm_image_sub_le_of_norm_deriv_right_le_segment
    (fun τ hτ => ((hf τ (hs.trans hτ.1)).continuousWithinAt).mono (fun _ hu => hs.trans hu.1))
    (fun τ hτ => (hf τ (hs.trans hτ.1)).mono (Ici_subset_Ici.2 (hs.trans hτ.1)))
    (fun τ hτ => hM τ (hs.trans hτ.1)) t ⟨hst, le_rfl⟩

end MathlibExt.Analysis.ODE.BarrierDissipation
