/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.WeylConjugateSpan
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Matrix.WeylOrbitTests

open scoped Matrix
open Module

private abbrev Mat (d : ℕ) := Matrix (ZMod d) (ZMod d) ℂ
private noncomputable abbrev W {d : ℕ} [NeZero d] (p : ZMod d × ZMod d) := weylShiftModulation p
private noncomputable abbrev orbit {d : ℕ} [NeZero d] (H : Mat d) :=
  Submodule.span ℂ (Set.range fun p => W p * H * (W p)ᴴ)
private noncomputable abbrev P (d : ℕ) [NeZero d] : Mat d := single 0 0 1

private theorem support_proj {d : ℕ} [NeZero d] (u : ZMod d × ZMod d) :
    ((W u)ᴴ * P d).trace ≠ 0 ↔ u.1 = 0 := by
  rw [P, trace_mul_single]; by_cases h : u.1 = 0 <;>
    simp [W, weylShiftModulation, conjTranspose_apply, h, eq_comm]

private theorem proj_dim (d : ℕ) [NeZero d] : finrank ℂ (orbit (P d)) = d := by
  let S := {u : ZMod d × ZMod d // ((W u)ᴴ * P d).trace ≠ 0}
  let e : S ≃ ZMod d := {
    toFun u := u.val.2
    invFun b := ⟨(0, b), (support_proj _).mpr rfl⟩
    left_inv u := Subtype.ext (Prod.ext ((support_proj _).mp u.prop).symm rfl)
    right_inv _ := rfl }
  exact (span_weyl_conjugates_eq_support (P d)).2.trans ((Nat.card_congr e).trans (Nat.card_zmod d))

-- The qubit computational-basis projector sees only I and Z, not either shift.
example : orbit (P 2) = Submodule.span ℂ ({1, W (0, 1)} : Set (Mat 2)) ∧
    finrank ℂ (orbit (P 2)) = 2 := by
  refine ⟨(span_weyl_conjugates_eq_support (P 2)).1.trans ?_, proj_dim 2⟩
  have hI : W (0, 0) = (1 : Mat 2) := by
    ext i j; change _ = (1 : Matrix (ZMod 2) (ZMod 2) ℂ) i j
    rw [Matrix.one_apply]; simp [W, weylShiftModulation]
  congr 1; ext A; constructor
  · rintro ⟨⟨⟨a, b⟩, h⟩, rfl⟩; have ha : a = 0 := (support_proj _).mp h; subst a
    change W (0, b) = 1 ∨ W (0, b) = W (0, 1)
    fin_cases b
    · exact Or.inl hI
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨(0, 0), (support_proj _).mpr rfl⟩, hI⟩
    · exact ⟨⟨(0, 1), (support_proj _).mpr rfl⟩, rfl⟩

-- In dimension three the same seed spans three dimensions; the phase below distinguishes
-- the two possible signs, which agree in dimension two.
example : finrank ℂ (orbit (P 3)) = 3 := proj_dim 3
example : let p : ZMod 3 × ZMod 3 := (0, 1)
    let u : ZMod 3 × ZMod 3 := (1, 0)
    W p * W u * (W p)ᴴ = ZMod.stdAddChar (1 : ZMod 3) • W u := by
  simpa using (weylShiftModulation_conjugate_character ((1, 0) : ZMod 3 × ZMod 3)).1 (0, 1)

private theorem char_two (i : ZMod 2) : ZMod.stdAddChar i = if i = 0 then 1 else -1 := by
  have h : ZMod.stdAddChar (1 : ZMod 2) ≠ 1 := fun h => one_ne_zero
    (ZMod.injective_stdAddChar (h.trans ZMod.stdAddChar.map_zero_eq_one.symm))
  have hs : ZMod.stdAddChar (1 : ZMod 2) ^ 2 = 1 := by
    rw [pow_two, ← AddChar.map_add_eq_mul, show (1 + 1 : ZMod 2) = 0 by decide,
      AddChar.map_zero_eq_one]
  fin_cases i
  · change ZMod.stdAddChar (0 : ZMod 2) = if (0 : ZMod 2) = 0 then 1 else -1
    simp
  · change ZMod.stdAddChar (1 : ZMod 2) = if (1 : ZMod 2) = 0 then 1 else -1
    rw [ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]; exact (sq_eq_one_iff.mp hs).resolve_left h

-- The trace-one outer product vv*/3, v=(1,1+i), is a pure seed. All four overlaps are nonzero.
private noncomputable def v (i : ZMod 2) : ℂ := if i = 0 then 1 else 1 + Complex.I
private noncomputable def pureQubit : Mat 2 := (3 : ℂ)⁻¹ • vecMulVec v (star v)
private theorem sum_two (f : ZMod 2 → ℂ) : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f

example : pureQubit.trace = 1 ∧ orbit pureQubit = ⊤ := by
  constructor
  · simp [pureQubit, trace, sum_two, v, vecMulVec, Complex.conj_I]
    ring_nf; norm_num
  · apply (span_weyl_conjugates_eq_top_iff pureQubit).mpr; rintro ⟨a, b⟩
    change (∑ j : ZMod 2, ∑ k : ZMod 2,
      star (if k = j + a then ZMod.stdAddChar (j * b) else 0) *
        ((3 : ℂ)⁻¹ * (v k * star (v j)))) ≠ 0
    simp_rw [sum_two, char_two]
    fin_cases a <;> fin_cases b <;>
      norm_num (config := { decide := true }) [v, Complex.conj_I] <;> ring_nf <;> norm_num


end Matrix.WeylOrbitTests
