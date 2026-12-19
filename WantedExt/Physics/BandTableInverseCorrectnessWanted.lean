/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Physics.HorizontalBandDraft
public import PhyslibExt.FluidDynamics.ToyVesselLoading

/-! # Recovering waterlines from a rational table of band areas -/

open Set

namespace WantedExt.Physics

/-- Consider `n > 0` bands with strictly increasing rational heights `h₀, …, hₙ` starting
at zero and positive rational areas `aᵢ`. In the fixed orientation the real cross-sectional
area `A` equals `aᵢ` on `[hᵢ, hᵢ₊₁)` and takes the last band's value at `hₙ`. Its values
outside `[0, hₙ]` do not matter.

Let `Cₖ` be the sum of `aⱼ * (hⱼ₊₁ - hⱼ)` over `j < k`. For a rational target volume `q`,
`horizontalBandDraft h a q` returns `none` outside `[0, Cₙ]`. Within this range it finds the
first band `i` whose upper volume `Cᵢ₊₁` is at least `q` and interpolates height linearly
in volume, returning `some (hᵢ + (q - Cᵢ) / aᵢ)`. A shared boundary uses the band below it;
the two extremes `0` and `Cₙ` give `some 0` and `some hₙ`, respectively.

For every `q : ℚ`, the set of all real waterlines `t` in `[0, hₙ]` for which the integral
of `A` from zero to `t` equals `q` is `{d}` if the result is `some d`, with `d` viewed as
a real number, and is empty if the result is `none`.

Source: [G. Strang and E. Herman, *Calculus Volume 2* (§2.2, slicing formula)][strangCalculus2]
for the volume integral; [G. Strang and E. Herman, *Calculus Volume 1* (§5.2, definition and
additivity of the definite integral)][strangCalculus1] for splitting at band boundaries;
[T. Driscoll and R. Braun, *Fundamentals of Numerical Computation* (§5.2, (5.2.1))][driscollFNC]
for linear interpolation, applied here with volume as the input and height as the output.
These sources do not prove the inverse statement for this lookup. -/
theorem_wanted band_table_inverse_correctness (n : ℕ) (hn : 0 < n)
    (h : Fin (n + 1) → ℚ) (hzero : h 0 = 0) (hh : StrictMono h)
    (a : Fin n → ℚ) (ha : ∀ i, 0 < a i) (A : ℝ → ℝ)
    (hband : ∀ i : Fin n, EqOn A (fun _ => (a i : ℝ)) (Ico (h i.castSucc : ℝ) (h i.succ : ℝ)))
    (htop : A (h (Fin.last n)) = (a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℝ)) :
    let b := fun i => (h i : ℝ)
    let H := b (Fin.last n)
    have hb : StrictMono b := Fin.strictMono_iff_lt_succ.mpr fun i =>
      Rat.cast_lt.mpr (sub_pos.mp (((horizontalBandDraft_spec n hn h hzero hh a ha).2.2.2.1 i).1))
    have hb0 : b 0 = 0 := by simp [b, hzero]
    have hH : 0 < H := hb0 ▸ hb (show (0 : Fin (n + 1)) < Fin.last n from hn)
    have hA : ∀ z ∈ Icc 0 H, 0 ≤ A z := by
      intro z hz
      rcases hz.2.eq_or_lt with rfl | hlt
      · rw [htop]
        exact Rat.cast_nonneg.mpr (ha _).le
      suffices ∀ j, z < b j → 0 ≤ A z from this (Fin.last n) hlt
      intro j
      induction j using Fin.induction with
      | zero => exact fun hlt => (not_lt_of_ge hz.1 (hb0 ▸ hlt)).elim
      | succ i ih =>
        intro hi
        rcases lt_or_ge z (b i.castSucc) with hlt | hle
        · exact ih hlt
        rw [hband i (show z ∈ Ico (b i.castSucc) (b i.succ) from ⟨hle, hi⟩)]
        exact Rat.cast_nonneg.mpr (ha i).le
    let V := (displaced_volume_draft H hH A hA
      ⟨n, b, hb, hb0, rfl, fun i =>
        ⟨fun _ => (a i : ℝ), continuousOn_const, (hband i).mono Ioo_subset_Ico_self⟩⟩).val
    ∀ q : ℚ, Subtype.val '' {t : Icc (0 : ℝ) H | (V t : ℝ) = (q : ℝ)} =
      match horizontalBandDraft h a q with
      | some d => {(d : ℝ)}
      | none => ∅

end WantedExt.Physics
