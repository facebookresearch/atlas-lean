/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Von Neumann regular commutative rings

A commutative ring `R` is von Neumann regular (every `x` has some `y` with `x * y * x = x`) if and
only if it is reduced and every principal ideal equals its double annihilator.

If `x * y * x = x` then `e = x * y` is idempotent with `e * x = x`, which gives reducedness and,
since `1 - e` annihilates `(x)`, the double-annihilator property. Conversely, in a reduced ring
`x` annihilates everything annihilating `x ^ 2`, so `x ∈ Ann (Ann (x ^ 2)) = (x ^ 2)`.

## Main results

* `forall_exists_mul_mul_eq_self_iff`: the characterisation.
-/

@[expose] public section

/-- A commutative ring is von Neumann regular (`∀ x, ∃ y, x * y * x = x`) if and only if every
principal ideal is its own double annihilator and the ring is reduced. -/
theorem forall_exists_mul_mul_eq_self_iff (R : Type*) [CommRing R] :
    (∀ x : R, ∃ y : R, x * y * x = x) ↔
      ((∀ x : R,
          (Ideal.span ({x} : Set R)).annihilator.annihilator = Ideal.span ({x} : Set R)) ∧
        IsReduced R) := by
  constructor
  · intro hreg
    refine ⟨?_, ⟨fun x hx => ?_⟩⟩
    · intro x
      apply le_antisymm
      · intro z hz
        obtain ⟨y, hy⟩ := hreg x
        have hsub :
            1 - x * y ∈ (Ideal.span ({x} : Set R)).annihilator := by
          rw [Submodule.mem_annihilator]
          intro n hn
          rw [smul_eq_mul]
          obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hn
          rw [← ha]
          calc
            (1 - x * y) * (a * x) = a * ((1 - x * y) * x) := by ring
            _ = 0 := by rw [show (1 - x * y) * x = 0 by
              calc
                (1 - x * y) * x = x - (x * y) * x := by ring
                _ = 0 := by rw [hy, sub_self], mul_zero]
        have hzero := (Submodule.mem_annihilator.mp hz) (1 - x * y) hsub
        rw [smul_eq_mul] at hzero
        rw [Ideal.mem_span_singleton']
        refine ⟨z * y, ?_⟩
        calc
          (z * y) * x = z * (x * y) := by ring
          _ = z - z * (1 - x * y) := by ring
          _ = z := by rw [hzero, sub_zero]
      · intro z hz
        rw [Submodule.mem_annihilator]
        intro n hn
        rw [smul_eq_mul]
        have hnx : n * x = 0 := by
          simpa only [smul_eq_mul] using
            (Submodule.mem_annihilator_span_singleton x n).mp hn
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hz
        rw [← ha]
        calc
          (a * x) * n = a * (n * x) := by ring
          _ = 0 := by rw [hnx, mul_zero]
    · obtain ⟨n, hn⟩ := hx
      obtain ⟨y, hy⟩ := hreg x
      let e := x * y
      have he : IsIdempotentElem e := by
        dsimp [e, IsIdempotentElem]
        calc
          (x * y) * (x * y) = (x * y * x) * y := by ring
          _ = x * y := by rw [hy]
      have hex : e * x = x := by
        dsimp [e]
        exact hy
      cases n with
      | zero =>
          have h10 : (1 : R) = 0 := by simpa using hn
          calc
            x = x * 1 := by rw [mul_one]
            _ = x * 0 := by rw [h10]
            _ = 0 := by rw [mul_zero]
      | succ n =>
          have hepow : e ^ (n + 1) = e := he.pow_succ_eq n
          have hezero : e ^ (n + 1) = 0 := by
            dsimp [e]
            rw [mul_pow, hn, zero_mul]
          rw [hepow] at hezero
          calc
            x = e * x := hex.symm
            _ = 0 := by rw [hezero, zero_mul]
  · rintro ⟨hann, hred⟩ x
    have hnil : ∀ x : R, IsNilpotent x → x = 0 := fun x hx => hx.eq_zero
    have hinter {z : R}
        (hzann : z ∈ (Ideal.span ({x} : Set R)).annihilator)
        (hzspan : z ∈ Ideal.span ({x} : Set R)) : z = 0 := by
      have hzx : z * x = 0 := by
        simpa only [smul_eq_mul] using
          (Submodule.mem_annihilator_span_singleton x z).mp hzann
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hzspan
      apply hnil z
      refine ⟨2, ?_⟩
      rw [pow_two]
      calc
        z * z = z * (a * x) := by rw [ha]
        z * (a * x) = a * (z * x) := by ring
        _ = 0 := by rw [hzx, mul_zero]
    have hxdouble :
        x ∈ (Ideal.span ({x ^ 2} : Set R)).annihilator.annihilator := by
      rw [Submodule.mem_annihilator]
      intro z hz
      rw [smul_eq_mul]
      have hzx2 : z * x ^ 2 = 0 := by
        simpa only [smul_eq_mul] using
          (Submodule.mem_annihilator_span_singleton (x ^ 2) z).mp hz
      have hxzann : x * z ∈ (Ideal.span ({x} : Set R)).annihilator := by
        rw [Submodule.mem_annihilator]
        intro n hn
        rw [smul_eq_mul]
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hn
        rw [← ha]
        calc
          (x * z) * (a * x) = a * (z * x ^ 2) := by ring
          _ = 0 := by rw [hzx2, mul_zero]
      have hxzspan : x * z ∈ Ideal.span ({x} : Set R) := by
        rw [Ideal.mem_span_singleton']
        exact ⟨z, by ring⟩
      exact hinter hxzann hxzspan
    have hxspan : x ∈ Ideal.span ({x ^ 2} : Set R) := by
      rw [← hann (x ^ 2)]
      exact hxdouble
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hxspan
    refine ⟨y, ?_⟩
    calc
      x * y * x = y * x ^ 2 := by ring
      _ = x := hy
