/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Bool

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Classical in
/-- **Block-parity discrepancy gives a disjointness communication lower bound.**
Consider $m$ disjoint blocks of $b$ sites each. All players except the first have a
unique common site per block; their arbitrary joint input is a uniform seed from a finite
nonempty set. The first player's independent uniform table selects each site with a fair
bit. Disjointness means none of the common sites is selected. Give a sample the sign
$(-1)$ to the power of the number of disjoint blocks. If accepting cylinder intersections
cover disjointness exactly and each one's signed mean has magnitude at most $D\ge0$,
there must be at least $2^{-m}/D$ of them (stated without division by $D$). In particular
$D\le4^{-m}$ and at most $2^c$ accepting leaves force $c\ge m$. The cover need not be
disjoint; the counting argument only uses its predicates, not their internal structure.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644), Ch. 5,
the paragraph after Lemma 5.9 (pp. 68–69 of the authors' early draft) (not read; unverified),
for the counting argument: the disjoint inputs have probability $2^{-m}$, the block sign is
constant on them, and summing over a cover of the disjoint inputs bounds its size. Derived here:
the arbitrary uniform seed with a site map, covering predicates that need not be disjoint, and
the per-leaf bound $D$. -/
theorem block_disjointness_witness {R L : Type*} [Fintype R] [Nonempty R] [Fintype L]
    (m b : ℕ) (site : R → Fin m → Fin b)
    (leaf : L → R → (Fin m → Fin b → Bool) → Bool) (D : ℝ) (d0 : 0 ≤ D) :
    let good := fun r (x : Fin m → Fin b → Bool) => ∀ j,x j (site r j)=false
    let sign := fun r (x : Fin m → Fin b → Bool) => ∏ j,if x j (site r j) then (1:ℝ) else -1
    (∀ r x,(∃ l,leaf l r x=true) ↔ good r x) →
    (∀ l, |𝔼 r,𝔼 x,if leaf l r x then sign r x else 0| ≤ D) →
    (𝔼 r,𝔼 x,if good r x then (1:ℝ) else 0) = 1/(2:ℝ)^m ∧
      1/(2:ℝ)^m ≤ Fintype.card L*D ∧
      ∀ c : ℕ, Fintype.card L≤2^c → D≤1/(4:ℝ)^m → m≤c := by
  intro good sign cover disc
  let bit (v : Bool) : ℝ := if v then 0 else 1
  have one (i : Fin b) : (𝔼 z : Fin b → Bool,bit (z i))=1/2 := by
    let e := Equiv.piCongrRight (fun j : Fin b => if j=i then Equiv.boolNot else Equiv.refl Bool)
    have H := Fintype.expect_equiv e (fun z => 1-bit (z i)) (fun z => bit (z i)) (fun z => by
      change 1-bit (z i)=bit ((if i=i then Equiv.boolNot else Equiv.refl Bool) (z i))
      cases z i <;> norm_num [bit,Equiv.boolNot])
    rw [expect_sub_distrib,Fintype.expect_const] at H; linarith
  have mass r : (𝔼 x,if good r x then (1:ℝ) else 0)=1/(2:ℝ)^m := by
    have eq x : (if good r x then (1:ℝ) else 0) = ∏ j,bit (x j (site r j)) := by
      have bval v : bit v=if v=false then 1 else 0 := by cases v <;> rfl
      simp_rw [bval,Fintype.prod_boole]; by_cases h : good r x <;> simp_all [good]
    have fact {T : Type} [Fintype T] (F : Fin m → T → ℝ) :
        (𝔼 x : Fin m → T, ∏ j,F j (x j))=∏ j,𝔼 z,F j z := by
      simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow,
        prod_div_distrib,prod_const,card_univ,Fintype.card_fin, ← Fintype.prod_sum]
    simp_rw [eq]; rw [fact (fun j (z : Fin b → Bool) => bit (z (site r j)))]; simp [one]
  let vol l := 𝔼 r,𝔼 x,if leaf l r x then (1:ℝ) else 0
  have bound l : vol l ≤ D := by
    have replace r x : (if leaf l r x then sign r x else 0)=
        (-1:ℝ)^m*(if leaf l r x then 1 else 0) := by
      by_cases e : leaf l r x=true
      · have g : ∀ j,x j (site r j)=false := (cover r x).mp ⟨l,e⟩
        simp [e,sign,g]
      · simp [e]
    have H := disc l; simp_rw [replace, ← mul_expect] at H
    simpa [vol,abs_mul,abs_pow,abs_of_nonneg (show 0 ≤ vol l by
      apply expect_nonneg; intro r _; apply expect_nonneg; intro x _; split <;> norm_num)] using H
  have p r x : (if good r x then (1:ℝ) else 0) ≤ ∑ l,if leaf l r x then 1 else 0 := by
    split_ifs with g
    · obtain ⟨l,e⟩ := (cover r x).mpr g
      simpa [e] using single_le_sum (s := univ) (f := fun j => if leaf j r x then (1:ℝ) else 0)
        (fun j _ => by split <;> norm_num) (mem_univ l)
    · apply sum_nonneg; intro j _; split <;> norm_num
  have low := expect_le_expect (s := univ) fun r _ => expect_le_expect (s := univ) fun x _ => p r x
  simp_rw [mass,Fintype.expect_const,expect_sum_comm] at low
  have final := low.trans ((sum_le_sum (s := univ) fun l _ => bound l).trans_eq (by simp :
    (∑ _l : L,D) = Fintype.card L*D))
  refine ⟨by simp [mass],final,?_⟩; intro c cap tiny
  have le : 1/(2:ℝ)^m ≤ (2:ℝ)^c*(1/(4:ℝ)^m) :=
    final.trans (mul_le_mul (by exact_mod_cast cap) tiny d0 (by positivity))
  have lt : (2:ℝ)^m ≤ (2:ℝ)^c := by
    rw [show (4:ℝ)^m=2^m*2^m by rw [← mul_pow]; norm_num] at le
    field_simp at le; nlinarith [pow_pos (by norm_num : (0:ℝ)<2) m]
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp lt

end MathlibExt.Computability.CommunicationComplexity
