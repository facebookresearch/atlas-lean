/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

/-- **One-rectangle trade-off for blocked disjointness.** There are $k>0$ blocks of $t$ pairs.
A row selects one member of one pair per block; a column selects one member of every pair.
Let $A$ be a family of rows and $B$ a nonempty family of columns such that every row in $A$
is disjoint from every column in $B$. Some integer $d$ satisfies $|A|k^k\le d^k$ and
$|B|2^d\le 2^{kt}$: the first inequality lower-bounds the number of pair positions forced
by the rows and the second bounds the possible columns.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 1, Claim 1.19, p. 24. -/
theorem blocked_disjointness_tradeoff {k t : ℕ} (hk : 0 < k)
    (A : Finset (Fin k → Fin t × Bool)) (B : Finset (Fin k → Fin t → Bool))
    (hB : B.Nonempty) (ok : ∀ a ∈ A, ∀ b ∈ B, ∀ i, b i (a i).1 ≠ (a i).2) :
    ∃ d : ℕ, A.card*k^k ≤ d^k ∧ B.card*2^d ≤ 2^(k*t) := by
  classical
  obtain ⟨b₀,h₀⟩ := hB
  let P (i : Fin k) := A.image fun a => (a i).1
  let d := ∑ i, (P i).card
  have rows : A.card ≤ ∏ i, (P i).card := by
    let enc (a : A) (i : Fin k) : P i := ⟨(a.val i).1,mem_image_of_mem _ a.property⟩
    have inj : Function.Injective enc := by
      intro a a' eq; apply Subtype.ext; funext i; apply Prod.ext
      · exact congrArg Subtype.val (congrFun eq i)
      · have same := congrArg Subtype.val (congrFun eq i)
        change (a.val i).1 = (a'.val i).1 at same
        have first := ok _ a.property _ h₀ i; have second := ok _ a'.property _ h₀ i
        rw [same] at first
        exact (by decide : ∀ a b c : Bool, c ≠ a → c ≠ b → a = b) _ _ _ first second
    simpa [Fintype.card_pi] using Fintype.card_le_of_injective enc inj
  have fixed (b : B) (i) (j) (hj : j ∈ P i) : b.val i j = b₀ i j := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj; have one := ok a ha _ b.property i
    have two := ok a ha _ h₀ i
    exact (by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a=b) _ _ _ one two
  let enc (b : B) (i : Fin k) (j : ↥(P i)ᶜ) := b.val i j.val
  have inj : Function.Injective enc := by
    intro b b' h; apply Subtype.ext; funext i j; by_cases u : j ∈ P i
    · exact (fixed b i j u).trans (fixed b' i j u).symm
    · exact congrFun (congrFun h i) ⟨j,mem_compl.mpr u⟩
  have cols : B.card ≤ ∏ i, 2^((P i)ᶜ.card) := by
    simpa only [Fintype.card_pi,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_coe,prod_const,card_univ]
      using Fintype.card_le_of_injective enc inj
  refine ⟨d,?_,?_⟩
  · have pos : 0 < (k:ℝ) := by exact_mod_cast hk
    have gm := Real.geom_mean_le_arith_mean (univ : Finset (Fin k)) (fun _ => 1)
      (fun i => ((P i).card : ℝ)) (by simp) (by simpa using pos) (by intros; positivity)
    simp only [Real.rpow_one,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,one_mul] at gm
    have h := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) gm k
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      inv_mul_cancel₀ pos.ne',Real.rpow_one,div_pow] at h
    have h' := (le_div_iff₀ (pow_pos pos _)).mp h
    exact (Nat.mul_le_mul_right _ rows).trans (by exact_mod_cast h')
  · apply (Nat.mul_le_mul_right _ cols).trans_eq
    dsimp [d]; rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    simp only [← pow_add,card_compl_add_card,Fintype.card_fin,prod_const,card_univ, ← pow_mul]; ring

end MathlibExt.Computability.CommunicationComplexity
