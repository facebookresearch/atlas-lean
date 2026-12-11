/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private def signOf (b : Bool) : ℝ := if b then -1 else 1
private abbrev Pair := Bool × Bool

private lemma moment {n} (S : Finset (Fin n)) (g : Pair → ℝ) :
    (𝔼 x : Fin n → Pair, ∏ i ∈ S, g (x i)) = (𝔼 u, g u)^S.card := by
  let q (i : Fin n) (u : Pair) := if i ∈ S then g u else 1
  have prod (x : Fin n → Pair) : (∏ i ∈ S, g (x i)) = ∏ i, q i (x i) := by
    simp [q]
  have e : (𝔼 x : Fin n → Pair, ∏ i, q i (x i)) = ∏ i, 𝔼 u, q i u := by
    simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
      prod_div_distrib,prod_const,card_univ, ← Fintype.prod_sum]
  simp_rw [prod]; rw [e]
  have byIndex (i) : (𝔼 u, q i u) = if i ∈ S then 𝔼 u, g u else 1 := by
    by_cases h : i ∈ S <;> simp [q,h]
  simp_rw [byIndex]; simp

/-- **The AND test on a parity.** On two independent uniform bit strings, compare the AND of
their parity answers with the parity answer on their coordinatewise AND. For a parity on $k$
positions, the probability of agreement is
$1/2+(3(1/2)^k-(-1/2)^k)/4$. In particular the empty parity and every single-bit parity pass
with certainty. The random input is indexed by independent pairs of bits, one per coordinate.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 7.8(a), p. 196, asks for the endpoint probabilities and suggests
the exact formula for the AND test on a parity. The formula and its two endpoint cases are
proved here. -/
theorem and_test_parity_probability {n : ℕ} (S : Finset (Fin n)) :
    let parity := fun x : Fin n → Bool => (∏ i ∈ S, (if x i then (-1 : ℝ) else 1)) = -1
    (𝔼 x : Fin n → Bool × Bool, if (parity (fun i => (x i).1) ∧ parity (fun i => (x i).2)) ↔
      parity (fun i => (x i).1 && (x i).2) then (1 : ℝ) else 0) =
      1 / 2 + (3 * (1 / 2)^S.card - (-1 / 2)^S.card) / 4 := by
  intro parity
  let A (x : Fin n → Pair) := ∏ i ∈ S, signOf (x i).1
  let B (x : Fin n → Pair) := ∏ i ∈ S, signOf (x i).2
  let C (x : Fin n → Pair) := ∏ i ∈ S, signOf ((x i).1 && (x i).2)
  have sign (v : Fin n → Bool) : (∏ i ∈ S, signOf (v i)) = 1 ∨ (∏ i ∈ S, signOf (v i)) = -1 := by
    apply mul_self_eq_one_iff.mp; rw [← prod_mul_distrib]; exact prod_eq_one fun i _ => by
      cases h : v i <;> norm_num [signOf,h]
  have point (x) : (if ((A x = -1 ∧ B x = -1) ↔ C x = -1) then (1 : ℝ) else 0) =
      1 / 2 + (C x + A x * C x + B x * C x - A x * B x * C x) / 4 := by
    rcases (show A x = 1 ∨ A x = -1 from sign _) with a|a <;>
      rcases (show B x = 1 ∨ B x = -1 from sign _) with b|b <;>
      rcases (show C x = 1 ∨ C x = -1 from sign _) with c|c <;> norm_num [a,b,c]
  change (𝔼 x, if ((A x = -1 ∧ B x = -1) ↔ C x = -1) then (1 : ℝ) else 0) = _
  simp only [point,expect_add_distrib, ← expect_div,expect_sub_distrib,Fintype.expect_const]
  simp only [A,B,C, ← prod_mul_distrib]
  rw [moment S (fun u => signOf (u.1 && u.2)),
    moment S (fun u => signOf u.1 * signOf (u.1 && u.2)),
    moment S (fun u => signOf u.2 * signOf (u.1 && u.2)),
    moment S (fun u => signOf u.1 * signOf u.2 * signOf (u.1 && u.2))]
  norm_num [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.sum_bool,signOf]
  ring

end BooleanCube
