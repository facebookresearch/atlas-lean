/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import MathlibExt.InformationTheory.BinaryKrawtchouk

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open MathlibExt.InformationTheory

/-- **Exact parity correlations of odd majority from the central Hamming slice.**
Distinguish one voter among $2m+1$ independent fair signs. Let $S$ consist of $k$ of the
other $2m$ voters. The correlation between majority and the parity of $S$ together with
the distinguished voter is $2^{-2m}\sum_{j=0}^m(-1)^j\binom{k}{j}\binom{2m-k}{m-j}$.
It vanishes when $k$ is odd. Every nonempty frequency can be written this way by naming
one of its voters first. The distinguished voter alone gives the central binomial mass.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 5.19 and (5.12)–(5.14), pp. 122–123, give the odd-majority
coefficients by level and relate them to a middle slice. The displayed alternating binomial
sum for the distinguished-voter indexing is proved here. -/
theorem exact_majority_spectrum (m : ℕ) (S : Finset (Fin (2 * m))) :
    let N := fun x : BoolCube (2 * m) => (univ.filter fun i => x i=false).card
    let maj := fun (b : Bool) x => if N x+(if b then 0 else 1) ≤ m then (1:ℝ) else -1
    let c := 𝔼 x, 𝔼 b, maj b x*cubeVal b*cubeChi (2 * m) S x
    c = (∑ j ∈ range (m+1), (-1:ℝ)^j*S.card.choose j*(2 * m-S.card).choose (m-j))/2^(2 * m) ∧
      (Odd S.card → c=0) := by
  intro N maj c
  let center : BoolCube (2 * m) := fun _ => true
  have middle : c = 𝔼 x, if N x=m then cubeChi (2 * m) S x else 0 := by
    apply expect_congr rfl; intro x _; rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    rcases lt_trichotomy (N x) m with h|h|h
    · simp [maj,h.ne,h.le,show N x+1 ≤ m by omega]
    · simp [maj,h]
    · simp [maj,h.ne',h.not_ge,show ¬ N x+1 ≤ m by omega]
  have distance x : hammingDist center x = N x := by
    dsimp [hammingDist,N,center]; congr 1; ext i; cases x i <;> simp
  constructor
  · rw [middle,expect_eq_sum_div_two_pow]
    simp_rw [← distance, ← sum_filter,sum_cubeChi_hammingDist]
    rw [eval_binaryKrawtchouk_natCast (by simpa using card_le_univ S)]
    simp [center,cubeChi]
  · intro odd
    let flip (x : BoolCube (2 * m)) := cubeMul x (fun _ => false)
    have eq x : N (flip x) = 2 * m-N x := by
      have h : univ.filter (fun i => flip x i=false) = (univ.filter fun i => x i=false)ᶜ := by
        ext i; cases b : x i <;> simp [flip,cubeMul,b]
      dsimp only [N]; rw [h,card_compl,Fintype.card_fin]
    have sym := expect_comp_cubeMul
      (fun x => if N x=m then cubeChi (2 * m) S x else 0) (fun _ => false)
    have pt x : (if N (flip x)=m then cubeChi (2 * m) S (flip x) else 0) =
        -(if N x=m then cubeChi (2 * m) S x else 0) := by
      have bound : N x ≤ 2 * m := by simpa [N] using card_le_univ (univ.filter fun i => x i=false)
      have h : N (flip x)=m ↔ N x=m := by rw [eq]; omega
      have co : cubeChi (2 * m) S (fun _ => false) = -1 := by simp [cubeChi,odd.neg_one_pow]
      by_cases yes : N x=m <;> simp [h,yes,flip,cubeChi_cubeMul,co]
    change (𝔼 x, if N (flip x)=m then cubeChi (2 * m) S (flip x) else 0) = _ at sym
    simp only [pt,expect_neg_distrib] at sym; rw [middle]; linarith

end BooleanCube
