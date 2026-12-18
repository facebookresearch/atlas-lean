/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Basic

namespace InformationTheory

open Finset

/-- **An adversarial feedback history preserves channel ambiguity.**
Let the input and message alphabets be finite and the output alphabet nonempty. Fix a
channel support relation and a number $\theta\ge0$. Suppose every input probability law
assigns at least $\theta$ mass to the inputs compatible with some single output. For any
deterministic encoder using past outputs, after $n$ uses some output history is compatible
with at least $\theta^n M$ of the original $M$ messages. Thus unique decoding on every history
requires $\theta^n M\le1$. A message survives a history if the channel permits each observed
output for the input that this message and the preceding feedback determine.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §23.3, proof of Theorem 23.7, (23.13)–(23.14), pp. 452–453, for the
finite-block converse. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem feedback_ambiguity_converse {M X Y : Type*} [Fintype M] [Fintype X]
    [Nonempty Y] (R : X → Y → Bool) (enc : List Y → M → X) {θ : ℝ} (hθ : 0 ≤ θ)
    (cover : ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 → ∃ y,
      θ ≤ ∑ x, if R x y then p x else 0) (n : ℕ) :
    let S : List Y → Finset M := List.rec univ fun y h s => s.filter fun m => R (enc h m) y
    (∃ h, h.length = n ∧ θ^n * Fintype.card M ≤ (S h).card) ∧
      ((∀ h, h.length = n → (S h).card ≤ 1) → θ^n * Fintype.card M ≤ 1) := by
  classical
  intro S
  have step h : ∃ y, θ*(S h).card ≤ (S (y::h)).card := by
    by_cases he : S h = ∅
    · exact ⟨Classical.arbitrary Y,by simp [he]⟩
    let f := enc h
    let a := fun x => ((S h).filter fun m => f m=x).card
    have c0 : 0 < ((S h).card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    have tally (u : Finset X) : ∑ x ∈ u, a x = ((S h).filter fun m => f m ∈ u).card :=
      sum_card_fiberwise_eq_card_filter _ _ _
    have mass : ∑ x, ((a x:ℝ)/(S h).card) = 1 := by
      rw [← sum_div,← Nat.cast_sum]; have e : ∑ x, a x = (S h).card := by simpa using tally univ
      rw [e,div_self c0.ne']
    obtain ⟨y,hy⟩ := cover _ (fun x => div_nonneg (Nat.cast_nonneg _) c0.le) mass
    refine ⟨y,?_⟩; let U := univ.filter fun x => R x y
    have e : (∑ x, if R x y then (a x : ℝ)/(S h).card else 0) =
        ((S (y::h)).card : ℝ)/(S h).card := by
      rw [← sum_filter,← sum_div,← Nat.cast_sum]; dsimp only [S,List.rec] at ⊢
      congr 2; simpa only [U,mem_filter,mem_univ,true_and] using tally U
    rw [e] at hy; exact (le_div_iff₀ c0).mp hy
  have path : ∀ t : ℕ, ∃ h : List Y, h.length = t ∧ θ^t*Fintype.card M ≤ (S h).card := by
    intro t; induction t with
    | zero => exact ⟨[],rfl,by simp [S]⟩
    | succ t ih =>
      obtain ⟨h,hh,le⟩ := ih; obtain ⟨y,hy⟩ := step h
      refine ⟨y::h,by simp [hh],?_⟩
      rw [pow_succ']; exact (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left le hθ :
        θ*θ^t*Fintype.card M ≤ θ*(S h).card).trans hy
  obtain ⟨h,hh,le⟩ := path n; exact ⟨⟨h,hh,le⟩,fun H => le.trans (by exact_mod_cast H h hh)⟩

end InformationTheory
