/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import MathlibExt.Analysis.ODE.GronwallIntegral

/-!
# Comparison principles for integral equations

A Carathéodory solution of `y' = f` on `[a, b]` is a continuous function with
`y(t) = y(a) + ∫ₐᵗ f` for `t ∈ [a, b]`; the integrand `f` is only integrable, so `y` is absolutely
continuous but need not be differentiable at every point (it is differentiable almost everywhere,
with `y' = f` there). This file gives sign and decay estimates for such solutions that use only the
integral equation and the sign of `f` on the set where the estimate could fail.

## Main results

* `neg_integral_le_of_integral_eq`: if `y(a) ≥ 0` and `f ≥ -g` wherever `y < 0`, with `g ≥ 0`
  integrable, then `y(t) ≥ -∫ₐᵗ g` on `[a, b]`.
* `nonneg_of_integral_eq`: positive invariance of the nonnegative orthant. If finitely many
  continuous `yᵢ` with `yᵢ(0) ≥ 0` solve `yᵢ(t) = yᵢ(0) + ∫₀ᵗ fᵢ` on `[0, T]` and
  `fᵢ ≥ -K ∑ⱼ max(-yⱼ, 0)` wherever `yᵢ < 0`, with `K ≥ 0`, then every `yᵢ ≥ 0` on `[0, T]`.
* `le_mul_exp_of_integral_eq`: if `f ≤ -κ y` on `[a, b]` with `κ ≥ 0`, then
  `y(t) ≤ y(a) e^{-κ (t - a)}` on `[a, b]`.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed.,
  Springer, 1998, Appendix C.2, the integral equation (INT) and Definition C.2.1 (p. 474), and
  Appendix C.3, Lemma C.3.1 (Bellman–Gronwall), (C.5)–(C.6) (p. 475).
-/

@[expose] public section

open MeasureTheory Real Set

namespace MathlibExt.Analysis.ODE

private theorem neg_integral_le_of_integral_eq_of_continuousOn {y f g : ℝ → ℝ} {a b : ℝ}
    (hy : ContinuousOn y (Icc a b)) (hya : 0 ≤ y a)
    (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hg0 : ∀ r ∈ Icc a b, 0 ≤ g r)
    (heq : ∀ t ∈ Icc a b, y t = y a + ∫ r in a..t, f r)
    (hfg : ∀ r ∈ Icc a b, y r < 0 → -g r ≤ f r) {t : ℝ} (ht : t ∈ Icc a b) :
    -∫ r in a..t, g r ≤ y t := by
  have hgi : ∀ x ∈ Icc a b, ∀ z ∈ Icc a b, IntervalIntegrable g volume x z := fun x hx z hz =>
    (hg.mono_set (uIcc_subset_Icc hx hz)).intervalIntegrable
  have hfi : ∀ x ∈ Icc a b, ∀ z ∈ Icc a b, IntervalIntegrable f volume x z := fun x hx z hz =>
    (hf.mono_set (uIcc_subset_Icc hx hz)).intervalIntegrable
  have haI : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  by_cases hyt : 0 ≤ y t
  · have : 0 ≤ ∫ r in a..t, g r :=
      intervalIntegral.integral_nonneg ht.1 fun r hr => hg0 r ⟨hr.1, hr.2.trans ht.2⟩
    linarith
  set K : Set ℝ := Icc a t ∩ y ⁻¹' Ici 0 with hK
  have hKc : IsClosed K :=
    (hy.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hKne : K.Nonempty := ⟨a, ⟨le_rfl, ht.1⟩, hya⟩
  have hKbdd : BddAbove K := ⟨t, fun s hs => hs.1.2⟩
  obtain ⟨⟨haτ, hτt⟩, hyτ⟩ : sSup K ∈ K := hKc.csSup_mem hKne hKbdd
  set τ := sSup K with hτ
  have hyτ' : 0 ≤ y τ := hyτ
  have hτI : τ ∈ Icc a b := ⟨haτ, hτt.trans ht.2⟩
  have hneg : ∀ r ∈ Ioo τ t, -g r ≤ f r := by
    intro r hr
    refine hfg r ⟨haτ.trans hr.1.le, hr.2.le.trans ht.2⟩ ?_
    by_contra h
    have hrK : r ∈ K := ⟨⟨haτ.trans hr.1.le, hr.2.le⟩, le_of_not_gt h⟩
    linarith [le_csSup hKbdd hrK, hr.1]
  have hsplit : y t = y τ + ∫ r in τ..t, f r := by
    rw [heq t ht, heq τ hτI, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals (hfi a haI τ hτI) (hfi τ hτI t ht)]
  have hmono : ∫ r in τ..t, -g r ≤ ∫ r in τ..t, f r :=
    intervalIntegral.integral_mono_on_of_le_Ioo hτt (hgi τ hτI t ht).neg (hfi τ hτI t ht) hneg
  have hgsplit : (∫ r in a..τ, g r) + ∫ r in τ..t, g r = ∫ r in a..t, g r :=
    intervalIntegral.integral_add_adjacent_intervals (hgi a haI τ hτI) (hgi τ hτI t ht)
  have hgaτ : 0 ≤ ∫ r in a..τ, g r :=
    intervalIntegral.integral_nonneg haτ fun r hr => hg0 r ⟨hr.1, hr.2.trans hτI.2⟩
  rw [intervalIntegral.integral_neg] at hmono
  linarith

/-- **Lower bound for an integral equation from the sign of its integrand.** Let `y(a) ≥ 0`
and `y(t) = y(a) + ∫ₐᵗ f` for every `t ∈ [a, b]`, where `f` is integrable on `[a, b]`.
The equation makes `y` continuous on this interval. Let `g` be integrable and nonnegative
on `[a, b]`, and suppose that `-g(r) ≤ f(r)` at every `r ∈ [a, b]` with `y(r) < 0`.
Then `-∫ₐᵗ g ≤ y(t)` for every `t ∈ [a, b]`; in particular `y ≥ 0` there when `g = 0`.

Source: Sontag, *Mathematical Control Theory*, 2nd ed. (1998), Appendix C.2, (INT) and
Definition C.2.1, p. 474 (the integral-equation notion of solution used here). -/
theorem neg_integral_le_of_integral_eq {y f g : ℝ → ℝ} {a b : ℝ}
    (hya : 0 ≤ y a) (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hg0 : ∀ r ∈ Icc a b, 0 ≤ g r)
    (heq : ∀ t ∈ Icc a b, y t = y a + ∫ r in a..t, f r)
    (hfg : ∀ r ∈ Icc a b, y r < 0 → -g r ≤ f r) {t : ℝ} (ht : t ∈ Icc a b) :
    -∫ r in a..t, g r ≤ y t := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hf' : IntegrableOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  have hprim : ContinuousOn (fun x => ∫ r in a..x, f r) (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hf'
  have hc : ContinuousOn (fun x => y a + ∫ r in a..x, f r) (Icc a b) :=
    continuousOn_const.add hprim
  have hy : ContinuousOn y (Icc a b) := hc.congr (fun x hx => heq x hx)
  exact neg_integral_le_of_integral_eq_of_continuousOn hy hya hf hg hg0 heq hfg ht

/-- **Positive invariance of the nonnegative orthant for integral equations.** Let `ι` be a
finite index type and, for each `i : ι`, let `yᵢ` be continuous on `[0, T]` with `yᵢ(0) ≥ 0` and
`yᵢ(t) = yᵢ(0) + ∫₀ᵗ fᵢ` for every `t ∈ [0, T]`, where `fᵢ` is integrable on `[0, T]`. Suppose
that `K ≥ 0` and that `-K ∑ⱼ max(-yⱼ(r), 0) ≤ fᵢ(r)` at every `r ∈ [0, T]` with `yᵢ(r) < 0`.
Then `yᵢ(t) ≥ 0` for every `i` and every `t ∈ [0, T]`.

Source: Sontag, *Mathematical Control Theory*, 2nd ed. (1998), Appendix C.2, (INT) and
Definition C.2.1, p. 474, and Appendix C.3, Lemma C.3.1 (Bellman–Gronwall), (C.5)–(C.6),
p. 475 (applied to the sum of the negative parts). -/
theorem nonneg_of_integral_eq {ι : Type*} [Fintype ι] {y f : ι → ℝ → ℝ} {T K : ℝ}
    (hK : 0 ≤ K) (hy : ∀ i, ContinuousOn (y i) (Icc 0 T)) (hy0 : ∀ i, 0 ≤ y i 0)
    (hf : ∀ i, IntegrableOn (f i) (Icc 0 T))
    (heq : ∀ i, ∀ t ∈ Icc 0 T, y i t = y i 0 + ∫ r in (0 : ℝ)..t, f i r)
    (hfK : ∀ i, ∀ r ∈ Icc 0 T, y i r < 0 → -(K * ∑ j, max (-y j r) 0) ≤ f i r)
    (i : ι) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ y i t := by
  set n : ℝ → ℝ := fun r => ∑ j, max (-y j r) 0 with hn
  have hnc : ContinuousOn n (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ => (hy j).neg.sup continuousOn_const
  have hni : IntegrableOn n (Icc 0 T) := hnc.integrableOn_Icc
  have hn0 : ∀ r ∈ Icc 0 T, 0 ≤ n r := fun r _ => Finset.sum_nonneg fun j _ => le_max_right _ _
  have hbound : ∀ s ∈ Icc 0 T,
      n s ≤ 0 + (Fintype.card ι * K) * ∫ r in (0 : ℝ)..s, n r := by
    intro s hs
    have hI : 0 ≤ ∫ r in (0 : ℝ)..s, n r :=
      intervalIntegral.integral_nonneg hs.1 fun r hr => hn0 r ⟨hr.1, hr.2.trans hs.2⟩
    have hj : ∀ j, max (-y j s) 0 ≤ K * ∫ r in (0 : ℝ)..s, n r := by
      intro j
      have h := neg_integral_le_of_integral_eq (g := fun r => K * n r) (hy0 j) (hf j)
        (hni.const_mul K) (fun r hr => mul_nonneg hK (hn0 r hr)) (heq j) (hfK j) hs
      rw [intervalIntegral.integral_const_mul] at h
      exact max_le (by linarith) (mul_nonneg hK hI)
    calc n s = ∑ j, max (-y j s) 0 := rfl
      _ ≤ ∑ _j : ι, K * ∫ r in (0 : ℝ)..s, n r := Finset.sum_le_sum fun j _ => hj j
      _ = 0 + (Fintype.card ι * K) * ∫ r in (0 : ℝ)..s, n r := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hg := le_mul_exp_of_le_add_integral (mul_nonneg (Nat.cast_nonneg _) hK) hni hn0 hbound
    t ht
  rw [zero_mul] at hg
  have hi : max (-y i t) 0 ≤ n t :=
    Finset.single_le_sum (f := fun j => max (-y j t) 0) (fun j _ => le_max_right _ _)
      (Finset.mem_univ i)
  have := le_max_left (-y i t) 0
  linarith

/-- **Exponential decay bound for an integral equation.** Let `y` be continuous on `[a, b]` with
`y(t) = y(a) + ∫ₐᵗ f` for every `t ∈ [a, b]`, where `f` is integrable on `[a, b]`, and suppose
that `κ ≥ 0` and `f(r) ≤ -κ y(r)` at every `r ∈ [a, b]`. Then `y(t) ≤ y(a) e^{-κ (t - a)}` for
every `t ∈ [a, b]`.

Source: Sontag, *Mathematical Control Theory*, 2nd ed. (1998), Appendix C.3, the
integrating-factor argument in the proof of Lemma C.3.1, p. 475, for the integral equation (INT)
of Appendix C.2, p. 474. -/
theorem le_mul_exp_of_integral_eq {y f : ℝ → ℝ} {a b κ : ℝ} (hκ : 0 ≤ κ)
    (hy : ContinuousOn y (Icc a b)) (hf : IntegrableOn f (Icc a b))
    (heq : ∀ t ∈ Icc a b, y t = y a + ∫ r in a..t, f r)
    (hfy : ∀ r ∈ Icc a b, f r ≤ -κ * y r) {t : ℝ} (ht : t ∈ Icc a b) :
    y t ≤ y a * exp (-κ * (t - a)) := by
  set c : ℝ → ℝ := fun r => y a * exp (-κ * (r - a)) with hc
  have hcd : ∀ r, HasDerivAt c (-κ * c r) r := by
    intro r
    have h1 : HasDerivAt (fun r => -κ * (r - a)) (-κ * 1) r :=
      ((hasDerivAt_id r).sub_const a).const_mul (-κ)
    have h2 := (h1.exp).const_mul (y a)
    convert h2 using 1
    simp only [hc]
    ring
  have hcc : Continuous c := by
    simp only [hc]
    fun_prop
  have hfi : IntegrableOn (fun r => -κ * c r - f r) (Icc a b) :=
    ((hcc.const_mul (-κ)).integrableOn_Icc).sub hf
  have hca : c a = y a := by simp [hc]
  have h := neg_integral_le_of_integral_eq_of_continuousOn (y := fun r => c r - y r)
    (f := fun r => -κ * c r - f r) (g := fun _ => 0) (hcc.continuousOn.sub hy)
    (by simp [hca]) hfi (integrableOn_zero) (fun _ _ => le_rfl) ?_ ?_ ht
  · simp only [intervalIntegral.integral_zero, neg_zero] at h
    have : c t = y a * exp (-κ * (t - a)) := rfl
    linarith
  · intro s hs
    have hfs : IntervalIntegrable f volume a s :=
      (hf.mono_set (uIcc_subset_Icc ⟨le_rfl, hs.1.trans hs.2⟩ hs)).intervalIntegrable
    have hcs : IntervalIntegrable (fun r => -κ * c r) volume a s :=
      (hcc.const_mul (-κ)).intervalIntegrable a s
    have hFTC : ∫ r in a..s, -κ * c r = c s - c a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hcd r) hcs
    rw [intervalIntegral.integral_sub hcs hfs, hFTC, heq s hs, hca]
    ring
  · intro r hr hneg
    have := hfy r hr
    nlinarith

end MathlibExt.Analysis.ODE
