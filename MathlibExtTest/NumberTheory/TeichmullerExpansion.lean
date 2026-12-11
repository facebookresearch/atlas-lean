/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TeichmullerExpansion
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Tests for Teichmüller expansion

These tests use the four-element field. They check convergence, both directions
of coefficient uniqueness, truncation at length three and its coefficients,
reduction modulo two, and the specified Hausdorff complete topology.
-/

namespace MathlibExtTest.NumberTheory.TeichmullerExpansion

open MathlibExt.NumberTheory.TeichmullerExpansionWanted

local notation "F" => GaloisField 2 2
local notation "W" => WittVector 2 F

private noncomputable def vector (u : F) : W :=
  WittVector.mk 2 (fun n => if n = 1 then u else 1)

example : ∃ u : F, u ^ 2 ≠ u := by
  classical
  by_contra! h
  let f : F → Bool := fun u => decide (u = 1)
  have hf : Function.Injective f := by
    intro x y hxy
    rcases eq_zero_or_one_of_sq_eq_self (h x) with hx | hx <;>
      rcases eq_zero_or_one_of_sq_eq_self (h y) with hy | hy <;> simp_all [f]
  have hcard := Nat.card_le_card_of_injective f hf
  have hc : Nat.card F = 4 := GaloisField.card 2 2 (by decide)
  simp [hc] at hcard

example (u : F) : (vector u).coeff 2 = 1 := by
  simp [vector]

example (u : F) : vector u ≠ 0 := by
  intro h
  have h0 := congrArg (fun a : W => a.coeff 0) h
  simp [vector] at h0

example (u : F) :
    letI : WithIdeal (W) := ⟨Ideal.span {((2 : ℕ) : W)}⟩
    HasSum (fun n : ℕ => ((2 : ℕ) : W) ^ n *
      WittVector.teichmuller 2 (((frobeniusEquiv (F) 2).symm ^ n)
        ((vector u).coeff n))) (vector u) :=
  ((teichmuller_expansion 2 (F)).1 (vector u)).1

example (u : F) (x : ℕ → F) :
    letI : WithIdeal (W) := ⟨Ideal.span {((2 : ℕ) : W)}⟩
    HasSum (fun n : ℕ => ((2 : ℕ) : W) ^ n *
      WittVector.teichmuller 2 (x n)) (vector u) →
      x 1 = (frobeniusEquiv (F) 2).symm u := by
  intro hx
  simpa [vector] using
    (((teichmuller_expansion 2 (F)).1 (vector u)).2 x).mp hx 1

example (u : F) (x : ℕ → F)
    (hx : ∀ n, x n = ((frobeniusEquiv (F) 2).symm ^ n)
      ((vector u).coeff n)) :
    letI : WithIdeal (W) := ⟨Ideal.span {((2 : ℕ) : W)}⟩
    HasSum (fun n : ℕ => ((2 : ℕ) : W) ^ n *
      WittVector.teichmuller 2 (x n)) (vector u) :=
  (((teichmuller_expansion 2 (F)).1 (vector u)).2 x).mpr hx

example (u : F) :
    letI : WithIdeal (W) := ⟨Ideal.span {((2 : ℕ) : W)}⟩
    ¬HasSum (fun n : ℕ => ((2 : ℕ) : W) ^ n *
      WittVector.teichmuller 2 (if n = 2 then 0 else
        ((frobeniusEquiv (F) 2).symm ^ n) ((vector u).coeff n)))
      (vector u) := by
  intro hx
  have h2 := (((teichmuller_expansion 2 (F)).1 (vector u)).2 _).mp hx 2
  simp [vector] at h2

example (u : F) (hu : u ^ 2 ≠ u) :
    letI : WithIdeal (W) := ⟨Ideal.span {((2 : ℕ) : W)}⟩
    ¬HasSum (fun n : ℕ => ((2 : ℕ) : W) ^ n *
      WittVector.teichmuller 2 ((vector u).coeff n)) (vector u) := by
  intro hx
  have h1 : u = (frobeniusEquiv (F) 2).symm u := by
    simpa [vector] using
      (((teichmuller_expansion 2 (F)).1 (vector u)).2 _).mp hx 1
  apply hu
  simpa only [frobeniusEquiv_def, RingEquiv.apply_symm_apply] using
    congrArg (frobeniusEquiv (F) 2) h1

example (u : F) :
    ∃ e : (W ⧸
        Ideal.span {((2 : ℕ) : W) ^ 3}) ≃+*
          TruncatedWittVector 2 3 (F),
      (∀ a, e (Ideal.Quotient.mk _ a) = WittVector.truncate 3 a) ∧
      (e (Ideal.Quotient.mk _ (vector u))).coeff ⟨1, by decide⟩ = u ∧
      (e (Ideal.Quotient.mk _ (vector u))).coeff ⟨2, by decide⟩ = 1 := by
  obtain ⟨e, he⟩ := (teichmuller_expansion 2 (F)).2.1 3 (by decide)
  refine ⟨e, he, ?_, ?_⟩ <;> rw [he, WittVector.coeff_truncate] <;> simp [vector]

example (u : F) :
    ∃ e : (W ⧸
        Ideal.span {((2 : ℕ) : W)}) ≃+* F,
      (∀ a, e (Ideal.Quotient.mk _ a) = a.coeff 0) ∧
      e (Ideal.Quotient.mk _ (vector u)) = 1 := by
  obtain ⟨e, he⟩ := (teichmuller_expansion 2 (F)).2.2.1
  refine ⟨e, he, ?_⟩
  rw [he]
  simp [vector]

example :
    letI : WithIdeal (W) := ⟨Ideal.span {((2 : ℕ) : W)}⟩
    T2Space (W) ∧ CompleteSpace (W) :=
  (teichmuller_expansion 2 (F)).2.2.2

end MathlibExtTest.NumberTheory.TeichmullerExpansion
