/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat

/-!
# Draft lookup in a table of horizontal bands

Cumulative volumes, first-band lookup, and rational draft interpolation for a nonempty table
with strictly increasing heights starting at zero and positive band areas. The specification
proves the prefix recurrence, strict monotonicity, range rejection, scan brackets, and endpoints.

Sources: G. Strang and E. Herman, *Calculus Volume 2*, §2.2, “Determining Volumes by Slicing,”
the constant-cross-section cylinder,
https://openstax.org/books/calculus-volume-2/pages/2-2-determining-volumes-by-slicing;
T. Driscoll and R. Braun, *Fundamentals of Numerical Computation*, §5.2, “Piecewise linear
interpolation,” Eq. (5.2.1), https://fncbook.com/pwlin/.
-/

namespace WantedExt.Physics

/-- Volume below a tabulated height, summing area times thickness over earlier bands. -/
public def horizontalBandVolume {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ)
    (k : Fin (n + 1)) : ℚ :=
  ∑ i : Fin n, if i.val < k.val then a i * (h i.succ - h i.castSucc) else 0

/-- The increasing finite scan selects the first band whose upper volume reaches `q`,
or `none` when no band qualifies. -/
public def horizontalBandIndex {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ)
    (q : ℚ) : Option (Fin n) :=
  Fin.find? fun i => decide (q ≤ horizontalBandVolume h a i.succ)

/-- Draft for a rational target volume `q`: write `Cᵢ` for the cumulative volume at height
`hᵢ` and `aᵢ` for band `i`'s area. Return `none` if `q < 0` or `q > Cₙ`. Otherwise choose
the least `i < n` with `q ≤ Cᵢ₊₁`; return `none` if there is no such band, and
`some (hᵢ + (q - Cᵢ) / aᵢ)` if there is one, using rational division
(division by zero gives zero). `none` is distinct from the rational height `some 0`. -/
public def horizontalBandDraft {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ)
    (q : ℚ) : Option ℚ :=
  if q < 0 ∨ horizontalBandVolume h a (Fin.last n) < q then none
  else (horizontalBandIndex h a q).map fun i =>
    h i.castSucc + (q - horizontalBandVolume h a i.castSucc) / a i

private theorem bandVolume_zero {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ) :
    horizontalBandVolume h a 0 = 0 := by
  simp [horizontalBandVolume]

private theorem bandVolume_succ {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ)
    (i : Fin n) :
    horizontalBandVolume h a i.succ =
      horizontalBandVolume h a i.castSucc + a i * (h i.succ - h i.castSucc) := by
  classical
  unfold horizontalBandVolume
  have split (j : Fin n) :
      (if j.val < i.succ.val then a j * (h j.succ - h j.castSucc) else 0) =
        (if j.val < i.castSucc.val then a j * (h j.succ - h j.castSucc) else 0) +
        (if j = i then a i * (h i.succ - h i.castSucc) else 0) := by
    by_cases heq : j = i
    · subst j
      simp
    · have hne : j.val ≠ i.val := fun e => heq (Fin.ext e)
      have hlt : j.val < i.succ.val ↔ j.val < i.castSucc.val := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      simp only [ite_eq_right heq, add_zero, hlt]
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  simp

private theorem bandIndex_some_iff {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ)
    (q : ℚ) (i : Fin n) :
    horizontalBandIndex h a q = some i ↔
      q ≤ horizontalBandVolume h a i.succ ∧
        ∀ j : Fin n, j < i → horizontalBandVolume h a j.succ < q := by
  simp [horizontalBandIndex, not_le]

/-- A nonempty table has rational heights `0 = h₀ < ⋯ < hₙ` and positive rational band areas.
All quantities use one consistent system of length, area and volume units; `q` is volume,
not load mass. The prefix volumes start at zero and each increment is area times thickness.
They are strictly increasing and all divisors are nonzero.

The draft lookup rejects exactly the volumes outside `[0, Cₙ]`. For every in-range volume,
the increasing scan finds its first successful band `i : Fin n`. Earlier tests fail,
`Cᵢ ≤ q ≤ Cᵢ₊₁`, and `Cᵢ < q` when `i > 0`. The returned height is
`hᵢ + (q - Cᵢ) / aᵢ`. Zero volume returns `some 0`, full volume returns `some hₙ`, and every
positive shared knot selects the band below it. Empty tables, repeated heights and zero-area
bands are excluded hypotheses.

Sources: G. Strang and E. Herman, *Calculus Volume 2*, §2.2, “Determining Volumes by Slicing,”
the constant-cross-section cylinder,
https://openstax.org/books/calculus-volume-2/pages/2-2-determining-volumes-by-slicing;
T. Driscoll and R. Braun, *Fundamentals of Numerical Computation*, §5.2, “Piecewise linear
interpolation,” Eq. (5.2.1), https://fncbook.com/pwlin/. Here the interpolation pairs are
(cumulative volume, height); the finite scan and lower-band knot convention specify the segment. -/
public theorem horizontalBandDraft_spec (n : ℕ) (hn : 0 < n)
    (h : Fin (n + 1) → ℚ) (hzero : h 0 = 0) (hh : StrictMono h)
    (a : Fin n → ℚ) (ha : ∀ i, 0 < a i) :
    let C := horizontalBandVolume h a
    let I := horizontalBandIndex h a
    let D := horizontalBandDraft h a
    C 0 = 0 ∧
    (∀ i : Fin n, C i.succ = C i.castSucc + a i * (h i.succ - h i.castSucc)) ∧
    StrictMono C ∧
    (∀ i : Fin n, 0 < h i.succ - h i.castSucc ∧ a i ≠ 0) ∧
    (∀ q : ℚ, D q = none ↔ q < 0 ∨ C (Fin.last n) < q) ∧
    (∀ q : ℚ, 0 ≤ q → q ≤ C (Fin.last n) →
      ∃ i : Fin n, I q = some i ∧
        (∀ j : Fin n, j < i → C j.succ < q) ∧
        C i.castSucc ≤ q ∧ q ≤ C i.succ ∧
        (0 < i.val → C i.castSucc < q) ∧
        D q = some (h i.castSucc + (q - C i.castSucc) / a i)) ∧
    D 0 = some 0 ∧
    D (C (Fin.last n)) = some (h (Fin.last n)) ∧
    (∀ i : Fin n, I (C i.succ) = some i ∧ D (C i.succ) = some (h i.succ)) := by
  let C := horizontalBandVolume h a
  let I := horizontalBandIndex h a
  let D := horizontalBandDraft h a
  have hz : C 0 = 0 := bandVolume_zero h a
  have hs (i : Fin n) : C i.succ = C i.castSucc + a i * (h i.succ - h i.castSucc) :=
    bandVolume_succ h a i
  have ht (i : Fin n) : 0 < h i.succ - h i.castSucc ∧ a i ≠ 0 :=
    ⟨sub_pos.mpr (hh (Fin.castSucc_lt_succ (i := i))), ne_of_gt (ha i)⟩
  have hm : StrictMono C := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    rw [hs i]
    exact lt_add_of_pos_right _ (mul_pos (ha i) (ht i).1)
  have hnonneg (k : Fin (n + 1)) : 0 ≤ C k := by
    rw [← hz]
    exact hm.monotone (Fin.zero_le k)
  have hex (q : ℚ) (hq : 0 ≤ q) (hmax : q ≤ C (Fin.last n)) :
      ∃ i : Fin n, I q = some i ∧
        (∀ j : Fin n, j < i → C j.succ < q) ∧
        C i.castSucc ≤ q ∧ q ≤ C i.succ ∧
        (0 < i.val → C i.castSucc < q) ∧
        D q = some (h i.castSucc + (q - C i.castSucc) / a i) := by
    have hiExists : ∃ i : Fin n, I q = some i := by
      cases he : I q with
      | none =>
        have hall : ∀ i : Fin n, ¬ q ≤ C i.succ := by
          simpa [I, horizontalBandIndex, Fin.find?_eq_none_iff] using he
        let lastBand : Fin n := ⟨n - 1, by omega⟩
        have hlast : lastBand.succ = Fin.last n := by
          apply Fin.ext
          simp only [Fin.val_succ, Fin.val_last]
          dsimp [lastBand]
          omega
        exact False.elim (hall lastBand (hlast ▸ hmax))
      | some i => exact ⟨i, rfl⟩
    obtain ⟨i, hi⟩ := hiExists
    obtain ⟨hu, hearlier⟩ := (bandIndex_some_iff h a q i).mp hi
    have hstrict (hpos : 0 < i.val) : C i.castSucc < q := by
      let j : Fin n := ⟨i.val - 1, by omega⟩
      have hj : j < i := by
        change i.val - 1 < i.val
        omega
      have hji : j.succ = i.castSucc := by
        apply Fin.ext
        change i.val - 1 + 1 = i.val
        omega
      simpa only [hji] using hearlier j hj
    have hl : C i.castSucc ≤ q := by
      by_cases hpos : 0 < i.val
      · exact (hstrict hpos).le
      · have hi0 : i.castSucc = 0 := by
          apply Fin.ext
          change i.val = 0
          omega
        simpa only [hi0, hz] using hq
    refine ⟨i, hi, hearlier, hl, hu, hstrict, ?_⟩
    have hrange : ¬ (q < 0 ∨ C (Fin.last n) < q) := by
      exact not_or.mpr ⟨not_lt.mpr hq, not_lt.mpr hmax⟩
    change horizontalBandDraft h a q = _
    rw [horizontalBandDraft, ite_eq_right hrange]
    change (I q).map _ = _
    rw [hi]
    rfl
  have hnone (q : ℚ) : D q = none ↔ q < 0 ∨ C (Fin.last n) < q := by
    by_cases hout : q < 0 ∨ C (Fin.last n) < q
    · change horizontalBandDraft h a q = none ↔ _
      rw [horizontalBandDraft, ite_eq_left hout]
      simp only [hout, iff_self]
    · have hq : 0 ≤ q := le_of_not_gt (fun e => hout (Or.inl e))
      have hmax : q ≤ C (Fin.last n) := le_of_not_gt (fun e => hout (Or.inr e))
      obtain ⟨i, _, _, _, _, _, hd⟩ := hex q hq hmax
      simp [hd, hout]
  have hknot (i : Fin n) : I (C i.succ) = some i ∧ D (C i.succ) = some (h i.succ) := by
    have hi : I (C i.succ) = some i := by
      apply (bandIndex_some_iff h a (C i.succ) i).mpr
      refine ⟨le_rfl, fun j hj => ?_⟩
      exact hm (Fin.succ_lt_succ_iff.mpr hj)
    have hrange : ¬ (C i.succ < 0 ∨ C (Fin.last n) < C i.succ) :=
      not_or.mpr ⟨not_lt.mpr (hnonneg i.succ),
        not_lt.mpr (hm.monotone (Fin.le_last i.succ))⟩
    refine ⟨hi, ?_⟩
    change horizontalBandDraft h a (C i.succ) = _
    rw [horizontalBandDraft, ite_eq_right hrange]
    change (I (C i.succ)).map _ = _
    rw [hi]
    simp only [Option.map_some, Option.some.injEq]
    rw [hs i, add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ (ht i).2]
    exact add_sub_cancel _ _
  have hzeroDraft : D 0 = some 0 := by
    let firstBand : Fin n := ⟨0, hn⟩
    have hf0 : firstBand.castSucc = 0 := rfl
    have hi : I 0 = some firstBand := by
      apply (bandIndex_some_iff h a 0 firstBand).mpr
      refine ⟨hnonneg firstBand.succ, ?_⟩
      intro j hj
      have : j.val < 0 := hj
      omega
    have hrange : ¬ ((0 : ℚ) < 0 ∨ C (Fin.last n) < 0) :=
      not_or.mpr ⟨lt_irrefl _, not_lt.mpr (hnonneg (Fin.last n))⟩
    change horizontalBandDraft h a 0 = _
    rw [horizontalBandDraft, ite_eq_right hrange]
    change (I 0).map _ = _
    rw [hi]
    change some (h firstBand.castSucc + (0 - C firstBand.castSucc) / a firstBand) = some 0
    rw [hf0, hz, hzero]
    simp
  have hfull : D (C (Fin.last n)) = some (h (Fin.last n)) := by
    let lastBand : Fin n := ⟨n - 1, by omega⟩
    have hlast : lastBand.succ = Fin.last n := by
      apply Fin.ext
      change n - 1 + 1 = n
      omega
    simpa only [hlast] using (hknot lastBand).2
  exact ⟨hz, hs, hm, ht, hnone, hex, hzeroDraft, hfull, hknot⟩

end WantedExt.Physics
