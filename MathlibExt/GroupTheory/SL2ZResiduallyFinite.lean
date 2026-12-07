/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Residual finiteness of the modular group

Entrywise reduction to a finite special linear group separates each nonidentity element of
`SL(2, ℤ)` from the identity: choose a modulus larger than the absolute value of a nonzero
entry of the difference from the identity matrix.

## References

* Clara Löh, [*Geometric Group Theory*](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf),
  lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022),
  Appendix B, Exercise sheet 6 (May 31, 2022), Exercise 2(1).
-/

public section

namespace MathlibExt.GroupTheory

open Matrix.SpecialLinearGroup (map)
open scoped MatrixGroups

/-- **The modular group is residually finite by congruence reduction.** The group `SL(2, ℤ)` is
residually finite. More precisely, each `A ≠ 1` has nonidentity image under entrywise reduction
to the finite group `SL(2, ZMod n)` for some natural modulus `n ≥ 2`.

See Clara Löh, *Geometric Group Theory* (July 29, 2022), Appendix B, Exercise sheet 6,
Exercise 2(1). -/
theorem sl2z_residually_finite_by_reduction :
    Group.ResiduallyFinite SL(2, ℤ) ∧
      ∀ A : SL(2, ℤ), A ≠ 1 → ∃ n : ℕ, 2 ≤ n ∧ Finite SL(2, ZMod n) ∧
        map (Int.castRingHom (ZMod n)) A ≠ 1 := by
  classical
  suffices h : ∀ A : SL(2, ℤ), A ≠ 1 → ∃ n : ℕ, 2 ≤ n ∧ Finite SL(2, ZMod n) ∧
      map (Int.castRingHom (ZMod n)) A ≠ 1 by
    refine ⟨Group.residuallyFinite_of_forall_exists_finite_monoidHom ?_, h⟩
    intro A hA
    obtain ⟨n, _, hfin, hne⟩ := h A hA
    exact ⟨SL(2, ZMod n), inferInstance, hfin, map (Int.castRingHom (ZMod n)), hne⟩
  intro A hA
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin 2, A i j ≠ (1 : SL(2, ℤ)) i j := by
    by_contra! h
    exact hA (Matrix.SpecialLinearGroup.ext A 1 h)
  let d := A i j - (1 : SL(2, ℤ)) i j
  have hd : d ≠ 0 := sub_ne_zero.mpr hij
  let n := d.natAbs + 1
  have hn : 2 ≤ n := Nat.succ_le_succ (Int.natAbs_pos.mpr hd)
  let : NeZero n := ⟨by omega⟩
  refine ⟨n, hn, inferInstance, fun heq ↦ hd ?_⟩
  have hmap := heq.trans (map_one (map (n := Fin 2) (Int.castRingHom (ZMod n)))).symm
  have hentry := congrArg (fun B : SL(2, ZMod n) ↦ B i j) hmap
  change (A i j : ZMod n) = ((1 : SL(2, ℤ)) i j : ZMod n) at hentry
  have hcast : (d : ZMod n) = 0 := by
    dsimp only [d]
    rw [Int.cast_sub, hentry, sub_self]
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd d n).mp hcast
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by
    rw [Int.natAbs_natCast]
    exact Nat.lt_succ_self _)

end MathlibExt.GroupTheory
