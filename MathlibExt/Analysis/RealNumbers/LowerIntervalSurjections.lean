/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Strictly smaller surjections onto an open interval

Postcompose the original map with a two-piece affine map of the target that fixes both ends.
The amount subtracted is positive in the interior and peaks at the prescribed input value.
-/

public section

open Set Function

namespace Real

private theorem lower_interval_map {c d : ℝ} (u v : Ioo c d) (hv : v < u) :
    ∃ h : Ioo c d → Ioo c d, StrictMono h ∧ Surjective h ∧ h u = v ∧ (∀ y, h y < y) ∧
      ∀ y ≠ u, (y : ℝ) - h y < (u : ℝ) - v := by
  change (v : ℝ) < u at hv
  let L := ((u : ℝ) - v) / ((u : ℝ) - c)
  let R := ((u : ℝ) - v) / (d - (u : ℝ))
  have hL : 0 < L := div_pos (sub_pos.mpr hv) (sub_pos.mpr u.2.1)
  have hR : 0 < R := div_pos (sub_pos.mpr hv) (sub_pos.mpr u.2.2)
  have hL' : L < 1 := (div_lt_one (sub_pos.mpr u.2.1)).mpr (by linarith [v.2.1])
  have eL : L * ((u : ℝ) - c) = (u : ℝ) - v := div_mul_cancel₀ _ (sub_pos.mpr u.2.1).ne'
  have eR : R * (d - (u : ℝ)) = (u : ℝ) - v := div_mul_cancel₀ _ (sub_pos.mpr u.2.2).ne'
  let H (t : ℝ) := max (t - L * (t - c)) (t - R * (d - t))
  have hcd := u.2.1.trans u.2.2
  have Hc : H c = c := by
    have h := mul_nonneg hR.le (sub_nonneg.mpr hcd.le)
    simp [H, max_eq_left (show c - R * (d - c) ≤ c by linarith)]
  have Hd : H d = d := by
    have h := mul_nonneg hL.le (sub_nonneg.mpr hcd.le)
    simp [H, max_eq_right (show d - L * (d - c) ≤ d by linarith)]
  have mono : StrictMono H := by
    intro x y hxy
    exact max_lt_max (by nlinarith [mul_pos (sub_pos.mpr hL') (sub_pos.mpr hxy)])
      (by nlinarith [mul_pos hR (sub_pos.mpr hxy)])
  have cont : Continuous H := by dsimp [H]; fun_prop
  let h (y : Ioo c d) : Ioo c d :=
    ⟨H y, by simpa only [Hc] using mono y.2.1, by simpa only [Hd] using mono y.2.2⟩
  refine ⟨h, fun _ _ hlt ↦ mono hlt, ?_, ?_, ?_, ?_⟩
  · intro z
    have hz : (z : ℝ) ∈ Ioo (H c) (H d) := by rw [Hc, Hd]; exact z.2
    obtain ⟨t, ht, he⟩ := intermediate_value_Ioo hcd.le cont.continuousOn hz
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  · apply Subtype.ext
    change H u = _
    simp [H, eL, eR]
  · intro y
    change H y < (y : ℝ)
    exact max_lt (sub_lt_self _ (mul_pos hL (sub_pos.mpr y.2.1)))
      (sub_lt_self _ (mul_pos hR (sub_pos.mpr y.2.2)))
  · intro y hy
    change (y : ℝ) - H y < _
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right (show (y : ℝ) < u from hlt) c) hL
      have hh : (y : ℝ) - L * (y - c) ≤ H y := le_max_left _ _
      linarith
    · have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_left (show (u : ℝ) < y from hgt) d) hR
      have hh : (y : ℝ) - R * (d - y) ≤ H y := le_max_right _ _
      linarith

/-- **A lower increasing surjection with a prescribed image and a unique largest drop.**
Let $f$ map a linear order strictly increasingly onto $(c,d)$. Fix an input $p$ and a value
$v\in(c,d)$ with $v<f(p)$. There is a strictly increasing surjection $g$ onto the same
interval such that $g(p)=v$ and $g(x)<f(x)$ everywhere. At every $x\ne p$ the displacement
$f(x)-g(x)$ is strictly less than $f(p)-v$.

Source: Existence of a smaller surjection on an open interval is posed in Jiří Lebl,
*Basic Analysis I*, v6.3, §3.6, Exercise 3.6.15, p. 154, https://www.jirka.org/ra/.
The prescribed image, unique maximizer, and general linear-order domain are derived here. -/
theorem exists_lower_surjection_with_unique_max_drop {X : Type*} [LinearOrder X] {c d : ℝ}
    {f : X → Ioo c d} (hf : StrictMono f) (hs : Surjective f) (p : X) (v : Ioo c d)
    (hv : v < f p) : ∃ g : X → Ioo c d, StrictMono g ∧ Surjective g ∧ g p = v ∧
      (∀ x, g x < f x) ∧ ∀ x ≠ p, (f x : ℝ) - g x < (f p : ℝ) - v := by
  obtain ⟨h, hm, ho, hp, hl, hu⟩ := lower_interval_map (f p) v hv
  exact ⟨h ∘ f, hm.comp hf, ho.comp hs, hp, fun x ↦ hl (f x),
    fun x hx ↦ hu (f x) (fun he ↦ hx (hf.injective he))⟩

/-- **Exact sizes of the largest downward displacement on an open interval.**
Suppose $f$ maps a linear order strictly increasingly onto $(c,d)$. Some strictly
increasing surjection $g$ onto $(c,d)$ lies strictly below $f$ and has $D$ as the greatest
value of $f(x)-g(x)$ exactly when $0<D<d-c$. Greatest value means an attained maximum.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §3.6, Exercise 3.6.15, p. 154,
https://www.jirka.org/ra/, asks for a smaller surjection between open intervals. The
classification of attainable maximum displacements is derived here. -/
theorem exists_lower_surjection_max_drop_iff {X : Type*} [LinearOrder X] {c d D : ℝ}
    {f : X → Ioo c d} (hf : StrictMono f) (hs : Surjective f) :
    (∃ g : X → Ioo c d, StrictMono g ∧ Surjective g ∧ (∀ x, g x < f x) ∧
      IsGreatest (range (fun x ↦ (f x : ℝ) - g x)) D) ↔ D ∈ Ioo 0 (d - c) := by
  constructor
  · rintro ⟨g, _, _, hl, ⟨⟨x, rfl⟩, _⟩⟩
    exact ⟨sub_pos.mpr (hl x), by linarith [(f x).2.2, (g x).2.1]⟩
  · intro hD
    obtain ⟨u, hlu, hud⟩ := exists_between (show c + D < d by linarith [hD.2])
    obtain ⟨p, he⟩ := hs ⟨u, by linarith [hD.1], hud⟩
    have hp : (f p : ℝ) = u := congrArg Subtype.val he
    let v : Ioo c d := ⟨u - D, by linarith, by linarith [hD.1]⟩
    have hv : v < f p := by change u - D < (f p : ℝ); linarith [hD.1]
    obtain ⟨g, hg, ho, gp, hl, hu⟩ := exists_lower_surjection_with_unique_max_drop hf hs p v hv
    have hit : (f p : ℝ) - g p = D := by rw [gp, hp]; dsimp [v]; ring
    refine ⟨g, hg, ho, hl, ⟨⟨p, hit⟩, ?_⟩⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = p
    · simpa [hx] using hit.le
    · have h := hu x hx
      rw [← gp, hit] at h
      exact h.le

/-- **A strictly smaller increasing surjection between the same open intervals.**
Given a strictly increasing surjection $f:(a,b)\to(c,d)$ of real intervals, one can choose
a strictly increasing surjection $g:(a,b)\to(c,d)$ whose value at every input is less than
the corresponding value of $f$.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §3.6,
Exercise 3.6.15, p. 154, https://www.jirka.org/ra/. -/
theorem exists_lower_strictMono_surjection_Ioo {a b c d : ℝ} {f : Ioo a b → Ioo c d}
    (hf : StrictMono f) (hs : Surjective f) :
    ∃ g : Ioo a b → Ioo c d, StrictMono g ∧ Surjective g ∧ ∀ x, g x < f x := by
  by_cases h : Nonempty (Ioo a b)
  · obtain ⟨p⟩ := h
    obtain ⟨v, hcv, hvu⟩ := exists_between (f p).2.1
    obtain ⟨g, hm, ho, _, hl, _⟩ := exists_lower_surjection_with_unique_max_drop hf hs p
      ⟨v, hcv, hvu.trans (f p).2.2⟩ hvu
    exact ⟨g, hm, ho, hl⟩
  · exact ⟨f, hf, hs, fun x ↦ (h ⟨x⟩).elim⟩

end Real
