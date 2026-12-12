/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Integration.DarbouxIntegral
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! # What a single Darboux gap says about oscillation -/

public section

open Set

namespace MathlibExt.Analysis.Integration

-- Along a partition clipped to [x,y], a cell either collapses to a point or both of
-- its new endpoints still belong to the original closed cell.
private lemma clipped_endpoints {x y u v : ℝ} (hxy : x ≤ y) (huv : u ≤ v) :
    let c := fun t => min y (max x t)
    c u = c v ∨ c u ∈ Icc u v ∧ c v ∈ Icc u v := by
  by_cases hv : v ≤ x
  · exact Or.inl (by simp [max_eq_left hv, max_eq_left (huv.trans hv)])
  by_cases hy : y ≤ u
  · exact Or.inl (by simp [max_eq_right (hxy.trans hy), max_eq_right ((hxy.trans hy).trans huv),
      min_eq_left hy, min_eq_left (hy.trans huv)])
  have huy := le_of_not_ge hy
  have hxv := le_of_not_ge hv
  exact Or.inr ⟨⟨le_min huy (le_max_right _ _), (min_le_right _ _).trans (max_le hxv huv)⟩,
    ⟨le_min huy (huv.trans (le_max_right _ _)), (min_le_right _ _).trans (max_le hxv le_rfl)⟩⟩

/-- **A single Darboux gap bounds all increments of a bounded function.** Let $P$ be a
partition of $[a,b]$ and let the real function $f$ be bounded there. If every cell has width
at least $\delta\ge0$, then $\delta|f(x)-f(y)|\le U(P,f)-L(P,f)$ for every $x,y\in[a,b]$.

Source: derived here in connection with Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.1, Exercise 5.1.15, p. 190, which asks about equality of the two sums, not a
quantitative bound. -/
theorem width_mul_abs_sub_le_darboux_gap {a b : ℝ} (P : Partition a b) {f : ℝ → ℝ}
    (hlo : BddBelow (f '' Icc a b)) (hhi : BddAbove (f '' Icc a b))
    {δ : ℝ} (hδ : 0 ≤ δ) (hwidth : ∀ i : Fin P.n, δ ≤ P.points i.succ - P.points i.castSucc)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    δ * |f x - f y| ≤ upperDarbouxSum f P - lowerDarbouxSum f P := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm]
    exact this hy hx (le_of_not_ge hxy)
  let c (t : ℝ) := min y (max x t)
  let g (i : Fin (P.n + 1)) := f (c (P.points i))
  have hends : (∑ i : Fin P.n, (g i.castSucc - g i.succ)) = f x - f y := by
    rw [Finset.sum_sub_distrib]
    have he := (Fin.sum_univ_succ g).symm.trans (Fin.sum_univ_castSucc g)
    have h0 : g 0 = f x := by simp [g, c, P.first, max_eq_left hx.1, min_eq_right hxy]
    have hn : g (Fin.last P.n) = f y := by simp [g, c, P.last, max_eq_right hx.2, min_eq_left hy.2]
    linarith only [he, h0, hn]
  rw [← hends, upperDarbouxSum, lowerDarbouxSum, ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hδ).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let u := P.points i.castSucc
  let v := P.points i.succ
  let S := f '' Icc u v
  have huv : u ≤ v := P.ordered.monotone Fin.castSucc_lt_succ.le
  have hsub : S ⊆ f '' Icc a b := image_mono (Icc_subset_Icc
    (P.first.symm.le.trans (P.ordered.monotone (Fin.zero_le _)))
    ((P.ordered.monotone (Fin.le_last _)).trans P.last.le))
  have hbelow : BddBelow S := BddBelow.mono hsub hlo
  have habove : BddAbove S := BddAbove.mono hsub hhi
  have hne : S.Nonempty := (nonempty_Icc.mpr huv).image f
  have hosc : 0 ≤ sSup S - sInf S := sub_nonneg.mpr (csInf_le_csSup hne hbelow habove)
  have hinc : |g i.castSucc - g i.succ| ≤ sSup S - sInf S := by
    rcases clipped_endpoints hxy huv with he | ⟨hu, hv⟩
    · change |f (c u) - f (c v)| ≤ _
      rw [show c u = c v from he, sub_self, abs_zero]; exact hosc
    · have h₁ : g i.castSucc ∈ S := ⟨_, hu, rfl⟩
      have h₂ : g i.succ ∈ S := ⟨_, hv, rfl⟩
      exact abs_sub_le_iff.mpr ⟨sub_le_sub (le_csSup habove h₁) (csInf_le hbelow h₂),
        sub_le_sub (le_csSup habove h₂) (csInf_le hbelow h₁)⟩
  change δ * _ ≤ sSup S * (v - u) - sInf S * (v - u)
  rw [← sub_mul, mul_comm (sSup S - sInf S)]
  exact (mul_le_mul_of_nonneg_left hinc hδ).trans (mul_le_mul_of_nonneg_right (hwidth i) hosc)

/-- **Equal Darboux sums on one partition characterize constant functions.** For a bounded
real function $f$ on $[a,b]$ and a partition $P$ of that interval, the lower and upper sums
on $P$ coincide exactly when $f(x)=f(a)$ throughout $[a,b]$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.1, Exercise 5.1.15, p. 190, for the implication from equality to constancy.
The converse is derived here. -/
theorem lowerDarbouxSum_eq_upperDarbouxSum_iff_constant {a b : ℝ} (P : Partition a b)
    {f : ℝ → ℝ} (hlo : BddBelow (f '' Icc a b)) (hhi : BddAbove (f '' Icc a b)) :
    lowerDarbouxSum f P = upperDarbouxSum f P ↔ ∀ x ∈ Icc a b, f x = f a := by
  constructor
  · intro h x hx
    by_cases hab : a = b
    · exact congrArg f (le_antisymm (hx.2.trans hab.ge) hx.1)
    let width (i : Fin P.n) := P.points i.succ - P.points i.castSucc
    have hn := P.n_pos_of_lt (P.a_le_b.lt_of_ne hab)
    obtain ⟨i, _, hmin⟩ := Finset.univ.exists_min_image width
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    have hw : 0 < width i := sub_pos.mpr (P.ordered Fin.castSucc_lt_succ)
    have hg := width_mul_abs_sub_le_darboux_gap P hlo hhi hw.le (fun j => hmin j (by simp))
      hx (left_mem_Icc.mpr P.a_le_b)
    rw [h, sub_self] at hg
    by_contra hne
    exact (not_le_of_gt (mul_pos hw (abs_pos.mpr (sub_ne_zero.mpr hne)))) hg
  · intro hc
    obtain ⟨hL, hLU, hU⟩ := lowerDarbouxSum_le_upperDarbouxSum_of_bounds
      (m := f a) (M := f a) (fun x hx => (hc x hx).ge) (fun x hx => (hc x hx).le) P
    exact le_antisymm hLU (hU.trans hL)

end MathlibExt.Analysis.Integration
