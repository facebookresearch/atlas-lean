/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Combinatorics
open Finset
open scoped BigOperators

/-- **Mean square change under relabeling is twice the best invariant approximation error.**
Let a finite group act on a finite nonempty set and let $f$ be a real score. Its average
$A$ over the group at each input is invariant. The squared distance to any invariant score
splits as the error to $A$ plus the squared distance from $A$ to that score, so the minimizer
is unique. Averaging the squared change of $f$ under a uniform group element and a uniform
input gives exactly twice its mean squared distance to $A$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.30(a–c), p. 39, which introduces relabeling Boolean
coordinates and asks about Fourier coefficients and a canonical form. The squared-distance
identities and unique optimal invariant real score for a finite group action are proved here;
the mean need not belong to the orbit and is not the exercise's canonical representative. -/
theorem relabeling_orbit_projection {G X : Type*} [Group G] [Fintype G] [Fintype X] [Nonempty X]
    [MulAction G X] (f : X → ℝ) :
    let A := fun x : X => 𝔼 g : G, f (g • x)
    let err := fun h k : X → ℝ => 𝔼 x, (h x - k x)^2
    (∀ (g : G) x, A (g • x) = A x) ∧
      (∀ h : X → ℝ, (∀ (g : G) x, h (g • x) = h x) →
        err f h = err f A + err A h ∧ (err f h = err f A ↔ h = A)) ∧
      (𝔼 g : G, 𝔼 x, (f (g • x) - f x)^2) = 2 * err f A := by
  classical
  intro A err
  have inv (k : G) x : A (k • x) = A x := by
    dsimp only [A]; simp_rw [← mul_smul]
    exact Fintype.expect_equiv (Equiv.mulRight k) _ _ fun _ => rfl
  have perm (g : G) (s : X → ℝ) : (𝔼 x, s (g • x)) = 𝔼 x, s x :=
    Fintype.expect_equiv (MulAction.toPerm g) _ _ fun _ => rfl
  have avg (s : X → ℝ) : (𝔼 x, 𝔼 g : G, s (g • x)) = 𝔼 x, s x := by
    rw [expect_comm]; simp_rw [perm]; exact Fintype.expect_const _
  have inner (h : X → ℝ) (hi : ∀ (g : G) x, h (g • x) = h x) :
      (𝔼 x, f x * h x) = 𝔼 x, A x * h x := by
    rw [← avg (fun x => f x * h x)]; simp_rw [hi, ← expect_mul]; rfl
  have expand (h k : X → ℝ) : err h k = (𝔼 x, h x ^ 2) - 2*(𝔼 x, h x*k x) + 𝔼 x, k x ^ 2 := by
    dsimp only [err]
    simp_rw [sub_sq, mul_assoc, expect_add_distrib, expect_sub_distrib, mul_expect]
  have aa : (𝔼 x, f x * A x) = 𝔼 x, A x ^ 2 := by rw [inner A inv]; simp only [sq]
  refine ⟨inv, ?_, ?_⟩
  · intro h hi
    have e : err f h = err f A + err A h := by simp_rw [expand]; rw [inner h hi, aa]; ring
    refine ⟨e, ?_⟩; rw [e, add_eq_left]; dsimp only [err]; rw [Fintype.expect_eq_sum_div_card,
      div_eq_zero_iff]; simp only [Nat.cast_eq_zero, Fintype.card_ne_zero, or_false]
    rw [sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _]; simp only [mem_univ, true_implies,
      sq_eq_zero_iff, sub_eq_zero]; exact ⟨fun h => (funext h).symm, fun h _ => congrFun h.symm _⟩
  · have fixed x : (𝔼 g : G, (f (g • x) - f x)^2) =
        (𝔼 g : G, f (g • x)^2) - 2 * (A x * f x) + f x^2 := by
      simp_rw [sub_sq, mul_assoc, expect_add_distrib, expect_sub_distrib]
      rw [← mul_expect, ← expect_mul, Fintype.expect_const]
    rw [expect_comm]; simp_rw [fixed, expect_add_distrib, expect_sub_distrib]
    rw [← mul_expect, avg (fun x => f x^2), expand, ← aa]
    have comm : (𝔼 x, A x*f x) = 𝔼 x, f x*A x := by simp_rw [mul_comm]
    rw [comm]; ring

end MathlibExt.Combinatorics
