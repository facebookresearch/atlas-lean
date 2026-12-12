/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Guessing with a limited message alphabet

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), p. 206. Vadhan asks about optimal prediction from a full observation. The
joint design of a compressed message and decoder, including the lossless menu criterion, is proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.CompressedSideGuessingMenu
open Finset
variable {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M]

/-- **Guessing score of a message protocol.** The joint mass of an observation and
label is weighted by the chance of transmitting the message and of guessing that label
from the message. Each row of the encoder and decoder is a probability distribution.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), p. 206. Vadhan uses predictors of a hidden label from side information.
This protocol first compresses the observation to a bounded alphabet. -/
noncomputable def success (p : X → Y → ℝ) (E : X → M → ℝ) (D : M → Y → ℝ) :=
  ∑ x,∑ m,∑ y,p x y*E x m*D m y

/-- **Optimal guessing menus and exact lossless compression.** A deterministic
encoder and decoder match or exceed every randomized protocol with the same finite nonempty
message alphabet and nonempty label set. For any full-information predictor maximizing each row,
its score can be attained using this alphabet exactly when some message-indexed menu contains a
row maximizer for every observation. The criterion includes ties and zero-mass rows;
the decoder need not use different guesses for different messages.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), p. 206. Vadhan asks about optimal prediction from an observed random
variable. Joint encoder-decoder optimization and the compression criterion are proved here. -/
theorem menu (p : X → Y → ℝ) [Nonempty Y] [Nonempty M] :
    let value := fun (f : X → M) (g : M → Y) ↦ ∑ x,p x (g (f x))
    ∃ f g,(∀ f' g',value f' g'≤value f g) ∧
      (∀ (E : X → M → ℝ) (D : M → Y → ℝ),(∀ x,(∀ m,0≤E x m) ∧ (∑ m,E x m)=1) →
        (∀ m,(∀ y,0≤D m y) ∧ (∑ y,D m y)=1) →
        success p E D≤value f g) ∧ ∀ a : X → Y,(∀ x y,p x y≤p x (a x)) →
        (value f g=(∑ x,p x (a x)) ↔ ∃ b : M → Y,∀ x,∃ m,p x (b m)=p x (a x)) := by
  classical
  intro value
  let V := fun z : (X → M) × (M → Y) ↦ value z.1 z.2
  obtain ⟨⟨f,g⟩,_,mx⟩ := exists_max_image univ V univ_nonempty
  have best f' g' : value f' g'≤value f g := mx (f',g') (mem_univ _)
  refine ⟨f,g,best,?_,?_⟩
  · intro E D he hd
    let r := fun m y ↦ ∑ x,p x y*E x m
    have regroup : success p E D=∑ m,∑ y,r m y*D m y := by
      dsimp only [success,r]; simp_rw [sum_mul]; rw [sum_comm]
      apply sum_congr rfl; intro m _; rw [sum_comm]
    have choice m : ∃ y,∀ z,r m z≤r m y := by
      obtain ⟨y,_,h⟩ := exists_max_image univ (r m) univ_nonempty
      exact ⟨y,fun z ↦ h z (mem_univ _)⟩
    choose b hb using choice
    have step m : (∑ y,r m y*D m y)≤r m (b m) := by
      have z := sum_le_sum (s := univ) (fun y _ ↦ mul_le_mul_of_nonneg_right (hb m y) ((hd m).1 y))
      rw [← mul_sum,(hd m).2,mul_one] at z; exact z
    have pick x : ∃ m,∀ z,p x (b z)≤p x (b m) := by
      obtain ⟨m,_,h⟩ := exists_max_image univ (fun m ↦ p x (b m)) univ_nonempty
      exact ⟨m,fun z ↦ h z (mem_univ _)⟩
    choose u hu using pick
    calc success p E D = _ := regroup
         _ ≤ ∑ m,r m (b m) := sum_le_sum fun m _ ↦ step m
         _ = ∑ x,∑ m,p x (b m)*E x m := sum_comm
         _ ≤ value u b := by
           apply sum_le_sum; intro x _; have z := sum_le_sum (s := univ)
             (fun m _ ↦ mul_le_mul_of_nonneg_right (hu x m) ((he x).1 m))
           rw [← mul_sum,(he x).2,mul_one] at z; exact z
         _ ≤ _ := best _ _
  · intro a peak; have bound := sum_le_sum (s := univ) (fun x _ ↦ peak x (g (f x)))
    constructor
    · intro eq; refine ⟨g,fun x ↦ ⟨f x,?_⟩⟩
      have z : (∑ x,(p x (a x)-p x (g (f x))))=0 := by rw [sum_sub_distrib,← eq]; exact sub_self _
      have ge x : 0 ≤ p x (a x) - p x (g (f x)) := sub_nonneg.mpr (peak x _)
      have row := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ ge j)).mp z x (mem_univ _)
      exact (sub_eq_zero.mp row).symm
    · rintro ⟨b,h⟩; choose u hu using h
      have z := best u b; change (∑ x,p x (b (u x)))≤value f g at z; simp_rw [hu] at z
      exact le_antisymm bound z

end MathlibExt.Probability.CompressedSideGuessingMenu
