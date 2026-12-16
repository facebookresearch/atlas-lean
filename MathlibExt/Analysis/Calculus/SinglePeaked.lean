/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Single-peaked functions

A differentiable function `f : ℝ → ℝ` is single-peaked when its derivative vanishes at a point `v`,
is positive below `v` and negative above it. Then `f` is strictly increasing up to `v` and
strictly decreasing from `v`, so `v`, the peak of `f`, is the only critical point of `f` and its
only maximizer.

## Main definitions

* `IsSinglePeaked`: single-peaked functions `ℝ → ℝ`.
* `peak`: the peak of a single-peaked function, and `0` for any other function.

## Main results

* `peak_spec`: the derivative vanishes at the peak, is positive below it and negative above it.
* `peak_eq_of_deriv_eq_zero`: the peak is the only critical point.
* `apply_lt_apply_peak`: the function is smaller at every other point than at its peak.
* `eq_peak_iff_forall_le`: the peak is the only maximizer.

## References

* S. Hart, I. Kremer and M. Perry, *Evidence games: truth and commitment*, American Economic
  Review 107(3) (2017), 690–713, https://doi.org/10.1257/aer.20150913; numbering of the authors'
  accepted manuscript, on the University of Warwick's repository (the version read).
-/

@[expose] public section

namespace MathlibExt.Analysis.Calculus.SinglePeaked

/-- **Single-peaked function.** A function `f : ℝ → ℝ` is single-peaked when it is differentiable
and some point `v` has `f' v = 0`, `f' x > 0` for every `x < v` and `f' x < 0` for every `x > v`,
where `f'` is the derivative of `f`.

Source: S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
Review* 107(3) (2017), 690–713; numbering of the authors' accepted manuscript (the version read):
Section 2, single-peaked functions (in condition (SP)). -/
def IsSinglePeaked (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∃ v, deriv f v = 0 ∧ (∀ x < v, 0 < deriv f x) ∧ ∀ x, v < x → deriv f x < 0

/-- **Peak of a single-peaked function.** For a single-peaked function `f : ℝ → ℝ`, its peak: the
point `v` with `f' v = 0`, `f' x > 0` for every `x < v` and `f' x < 0` for every `x > v`, where
`f'` is the derivative of `f`; `0` for a function that is not single-peaked.

Source: introduced here, for the peak of a single-peaked function of S. Hart, I. Kremer and
M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713;
numbering of the authors' accepted manuscript (the version read): Section 2, which is stated there
for single-peaked functions only. -/
noncomputable def peak (f : ℝ → ℝ) : ℝ :=
  open Classical in if h : IsSinglePeaked f then Classical.choose h.2 else 0

/-- **The derivative's signs around the peak.** For a single-peaked function `f : ℝ → ℝ` with peak
`v`, the derivative `f'` of `f` has `f' v = 0`, `f' x > 0` for every `x < v` and `f' x < 0` for
every `x > v`.

Source: derived here, from the definition of a single-peaked function in S. Hart, I. Kremer and
M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713;
numbering of the authors' accepted manuscript (the version read): Section 2. -/
theorem peak_spec {f : ℝ → ℝ} (hf : IsSinglePeaked f) :
    deriv f (peak f) = 0 ∧ (∀ x < peak f, 0 < deriv f x) ∧ ∀ x, peak f < x → deriv f x < 0 := by
  classical
  rw [peak, dite_eq_left hf]
  exact Classical.choose_spec hf.2

/-- **The peak is the only critical point.** If `f : ℝ → ℝ` is single-peaked and its derivative
vanishes at `v`, then `v` is the peak of `f`.

Source: derived here, from the definition of a single-peaked function in S. Hart, I. Kremer and
M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713;
numbering of the authors' accepted manuscript (the version read): Section 2. -/
theorem peak_eq_of_deriv_eq_zero {f : ℝ → ℝ} (hf : IsSinglePeaked f) {v : ℝ}
    (hv : deriv f v = 0) : peak f = v := by
  obtain ⟨-, hlt, hgt⟩ := peak_spec hf
  rcases lt_trichotomy v (peak f) with h | h | h
  · exact absurd hv (hlt v h).ne'
  · exact h.symm
  · exact absurd hv (hgt v h).ne

/-- **A single-peaked function is largest at its peak.** If `f : ℝ → ℝ` is single-peaked with
peak `v`, then `f x < f v` for every `x ≠ v`.

Source: S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
Review* 107(3) (2017), 690–713; numbering of the authors' accepted manuscript (the version read):
Section 2, the remark after the definition of a single-peaked function, that such a function has a
global maximum at `v`, is strictly increasing up to `v` and is strictly decreasing from `v`. -/
theorem apply_lt_apply_peak {f : ℝ → ℝ} (hf : IsSinglePeaked f) {x : ℝ} (hx : x ≠ peak f) :
    f x < f (peak f) := by
  obtain ⟨-, hlt, hgt⟩ := peak_spec hf
  have hcont : ∀ s : Set ℝ, ContinuousOn f s := fun s => hf.1.continuous.continuousOn
  rcases lt_or_gt_of_ne hx with h | h
  · have hmono : StrictMonoOn f (Set.Iic (peak f)) :=
      strictMonoOn_of_deriv_pos (convex_Iic _) (hcont _) fun y hy => by
        rw [interior_Iic] at hy
        exact hlt y hy
    exact hmono (Set.mem_Iic.2 h.le) (Set.mem_Iic.2 le_rfl) h
  · have hanti : StrictAntiOn f (Set.Ici (peak f)) :=
      strictAntiOn_of_deriv_neg (convex_Ici _) (hcont _) fun y hy => by
        rw [interior_Ici] at hy
        exact hgt y hy
    exact hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h

/-- **The peak is the only maximizer.** If `f : ℝ → ℝ` is single-peaked, a point `v` is the peak
of `f` if and only if `f x ≤ f v` for every `x`.

Source: derived here, from the remark after the definition of a single-peaked function in S. Hart,
I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3)
(2017), 690–713; numbering of the authors' accepted manuscript (the version read): Section 2, that
such a function has a global maximum at its peak. -/
theorem eq_peak_iff_forall_le {f : ℝ → ℝ} (hf : IsSinglePeaked f) {v : ℝ} :
    v = peak f ↔ ∀ x, f x ≤ f v := by
  constructor
  · rintro rfl x
    by_cases hx : x = peak f
    · rw [hx]
    · exact (apply_lt_apply_peak hf hx).le
  · intro h
    by_contra hv
    exact absurd (h (peak f)) (not_le.2 (apply_lt_apply_peak hf hv))

end MathlibExt.Analysis.Calculus.SinglePeaked
