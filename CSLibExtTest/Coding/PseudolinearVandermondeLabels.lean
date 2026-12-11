/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.PseudolinearVandermondeLabels

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode
open Cslib.CodingTheory.PseudolinearVandermonde Module Matrix Finset

-- The quadratic extension of the ternary field has eight nonzero labels. For L=2 the check
-- has three scalar rows; any pair is independent but the affine line (1,0),(1,1),(1,2)
-- sums to zero with all coefficients one. This gives exact kernel distance three.
private abbrev K := GaloisField 3 2
private noncomputable def b : Basis (Fin 2) (ZMod 3) K :=
  finBasisOfFinrankEq _ _ (GaloisField.finrank 3 (by decide))
private abbrev P := Position (ZMod 3) 2
private def point (a : ZMod 3) : P := ⟨![1,a], fun h ↦ one_ne_zero (congrFun h 0)⟩

example : Fintype.card P = 8 ∧ Fintype.card (Rows 2 1) = 3 ∧ (code b 1).minDist = 3 := by
  have hp := parameters b 1 (by decide)
  refine ⟨by rw [hp.1, ZMod.card]; decide, hp.2.1, le_antisymm ?_ (minDist_code b 1)⟩
  let S : Finset P := {point 0, point 1, point 2}
  let w (j : P) : ZMod 3 := if j ∈ S then 1 else 0
  have h₀ : point 0 ≠ point 1 := by decide
  have h₁ : point 0 ≠ point 2 := by decide
  have h₂ : point 1 ≠ point 2 := by decide
  have hwt : hammingNorm w = 3 := by
    have he : univ.filter (fun j ↦ w j ≠ 0) = S := by ext j; simp [w]
    change (univ.filter _).card = 3
    rw [he]; simp [S, h₀, h₁, h₂]
  have hcol (r) (a : ZMod 3) : check b 1 r (point a) =
      (match r with | none => 1 | some (_,z) => (point a).val z) := by
    cases r with
    | none => rfl
    | some x =>
      obtain ⟨i,z⟩ := x; fin_cases i
      change b.equivFun ((b.equivFun.symm (point a).val)^1) z = _
      rw [pow_one, LinearEquiv.apply_symm_apply]
  have hw : w ∈ code b 1 := by
    apply mem_ofParityCheck.mpr; funext r
    change (∑ j, check b 1 r j * w j) = 0
    rw [← sum_subset (subset_univ S) (fun j _ hj ↦ by simp [w,hj])]
    simp [S, w, h₀, h₁, h₂, hcol]
    cases r with
    | none => decide
    | some x => obtain ⟨i,z⟩ := x; fin_cases i; fin_cases z <;> decide
  rw [minDist_eq_minWeight]
  exact (minWeight_le hw (hammingNorm_pos_iff.mp (by omega))).trans (by rw [hwt]; norm_num)

-- Zero is not the Vandermonde vector at zero: its scalar head must disappear.
example : label b 2 0 = 0 ∧ packed b 2 (0 : K) none = 1 := ⟨(label_boundary b 2).1, rfl⟩
