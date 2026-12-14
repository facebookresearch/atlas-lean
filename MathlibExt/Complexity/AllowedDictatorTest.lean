/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private abbrev Coin := Bool × Bool × Bool
private def pick (j : Fin 3) (c : Coin) := if j = 0 then c.1 else if j = 1 then c.2.1
  else if c.2.2 then c.1 else c.2.1
private def view {n} (j : Fin 3) (r : Fin n → Coin) (i : Fin n) := pick j (r i)
private lemma factor {n} (h : Fin n → Coin → ℝ) : (𝔼 r : Fin n → Coin, ∏ i, h i (r i)) =
    ∏ i, 𝔼 u, h i u := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    prod_div_distrib,prod_const,card_univ, ← Fintype.prod_sum]
private lemma single (j : Fin 3) : (𝔼 c : Coin, cubeVal (pick j c)) = 0 := by
  fin_cases j <;> norm_num [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,
    Fintype.sum_bool,pick,cubeVal]
private lemma unary {n} (j : Fin 3) (f : BoolCube n → ℝ) : (𝔼 r, f (view j r)) = 𝔼 x, f x := by
  have one (S : Finset (Fin n)) : (𝔼 r, cubeChi n S (view j r)) = if S = ∅ then 1 else 0 := by
    have prod r : cubeChi n S (view j r) = ∏ i, if i ∈ S then cubeVal (pick j (r i)) else 1 := by
      simp [cubeChi,view]
    simp_rw [prod]; rw [factor (fun i c => if i ∈ S then cubeVal (pick j c) else 1)]
    by_cases e : S = ∅
    · simp [e]
    · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr e; rw [ite_eq_right e]
      exact prod_eq_zero (mem_univ i) (by simpa [hi] using single j)
  conv_lhs => enter [2,r]; rw [← sum_boolFourierCoeff_mul_cubeChi f (view j r)]
  simp_rw [expect_sum_comm, ← mul_expect,one]; simp [mul_ite, ← expect_eq_boolFourierCoeff_empty]
private lemma pair {n} (S : Finset (Fin n)) (j k : Fin 3) :
    (𝔼 r, cubeChi n S (view j r) * cubeChi n S (view k r)) =
      (𝔼 c : Coin, cubeVal (pick j c)*cubeVal (pick k c))^S.card := by
  let h (i : Fin n) (c : Coin) := if i ∈ S then cubeVal (pick j c)*cubeVal (pick k c) else 1
  have eq r : cubeChi n S (view j r) * cubeChi n S (view k r) = ∏ i, h i (r i) := by
    simp [h,cubeChi,view,prod_mul_distrib]
  simp_rw [eq]; rw [factor]; have pt i : (𝔼 c, h i c) = if i ∈ S then
      𝔼 c : Coin, cubeVal (pick j c)*cubeVal (pick k c) else 1 := by
        by_cases hi : i∈S <;> simp [h,hi]
  simp [pt]
private noncomputable def reject {n} (f : BoolCube n → ℝ) : ℝ := 𝔼 r : Fin n → Coin,
  if f (view 2 r) ≠ f (view 0 r) ∧ f (view 2 r) ≠ f (view 1 r) then 1 else 0
private lemma parity_rej {n} (S : Finset (Fin n)) (hs : S.Nonempty) :
    reject (cubeChi n S) = (1-2*(1/2:ℝ)^S.card)/4 := by
  let x j r := cubeChi n S (view j r)
  have eq r : (if x 2 r ≠ x 0 r ∧ x 2 r ≠ x 1 r then (1:ℝ) else 0) =
      (1+x 0 r*x 1 r-x 0 r*x 2 r-x 1 r*x 2 r)/4 := by
    rcases cubeChi_eq_one_or_neg_one S (view 0 r) with a|a <;>
      rcases cubeChi_eq_one_or_neg_one S (view 1 r) with b|b <;>
      rcases cubeChi_eq_one_or_neg_one S (view 2 r) with c|c <;> norm_num [x,a,b,c]
  change (𝔼 r, if x 2 r ≠ x 0 r ∧ x 2 r ≠ x 1 r then (1:ℝ) else 0) = _
  simp only [eq, ← expect_div,expect_sub_distrib,expect_add_distrib,Fintype.expect_const,x,pair]
  norm_num [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.sum_bool,pick,cubeVal,
    hs.card_pos.ne']; ring
private lemma transfer {n} (f g : BoolCube n → ℝ) : reject g ≤ reject f + 3*boolDist f g := by
  let d (x) : ℝ := if f x ≠ g x then 1 else 0
  have cmp r : (if g (view 2 r) ≠ g (view 0 r) ∧ g (view 2 r) ≠ g (view 1 r) then (1:ℝ) else 0) ≤
      (if f (view 2 r) ≠ f (view 0 r) ∧ f (view 2 r) ≠ f (view 1 r) then 1 else 0) +
      d (view 0 r)+d (view 1 r)+d (view 2 r) := by dsimp only [d]; split_ifs <;> grind
  have h := expect_le_expect (s := univ) (fun r _ => cmp r)
  simp only [expect_add_distrib,unary] at h
  change reject g ≤ reject f+ (𝔼 x,d x)+(𝔼 x,d x)+(𝔼 x,d x) at h
  change reject g ≤ reject f+3*(𝔼 x,d x); linarith

/-- **A three-query tester for allowed dictators.** Fix a set $A$ of permitted positions on
an $n$-bit sign cube $\{-1,1\}^n$, and a function $f$ on the cube with values in $\{-1,1\}$. A
dictator returns one input coordinate unchanged. Choose equally among three checks: BLR
linearity ($f(x)f(y)=f(xy)$ for independent uniform inputs and coordinatewise product); a
selector check (for independent uniform $x, y$, each coordinate $w_i$ of a third input $w$ is
$x_i$ or $y_i$ by an independent fair choice, and $f(w)$ must equal $f(x)$ or $f(y)$); and a
mask check ($f(x)f(xz)=-1$ for uniform $x$, where $z$ is negative exactly on $A$). Every
permitted dictator passes. For $0\le\varepsilon\le1$, rejection at most $\varepsilon/100$
implies disagreement on at most an $\varepsilon$ fraction of the uniform cube with a permitted
dictator.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §7.1, Theorem 7.9, pp. 177–178.
The source states a 3-query tester with rejection rate .01 that uses the BLR and NAE tests and
local correction; it does not state this selector-check variant or its rejection rate. -/
theorem allowed_dictator_test {n : ℕ} (A : Finset (Fin n)) (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    let z := fun i => decide (i ∉ A)
    let pickFail := 𝔼 r : Fin n → Bool × Bool × Bool,
      let x := fun i => (r i).1
      let y := fun i => (r i).2.1
      if f (fun i => if (r i).2.2 then x i else y i) ≠ f x ∧
        f (fun i => if (r i).2.2 then x i else y i) ≠ f y then (1:ℝ) else 0
    let mask := 𝔼 x, if f x*f (cubeMul x z) ≠ -1 then (1:ℝ) else 0
    let fail := (1-blrAcceptProb f+pickFail+mask)/3
    ((∃ i ∈ A, f = fun x => cubeVal (x i)) → fail = 0) ∧
      ∀ ε ∈ Set.Icc (0:ℝ) 1, fail ≤ ε/100 → ∃ i ∈ A, boolDist f (fun x => cubeVal (x i)) ≤ ε := by
  classical
  intro z pickFail mask fail
  have sel : pickFail = reject f := rfl
  have cube (i : Fin n) (x y : BoolCube n) :
      cubeVal ((cubeMul x y) i) = cubeVal (x i)*cubeVal (y i) := by
    simpa only [cubeChi_singleton] using cubeChi_cubeMul ({i} : Finset (Fin n)) x y
  constructor
  · rintro ⟨i,hi,eq⟩; dsimp only [fail,mask,pickFail,z]; simp only [eq,blrAcceptProb,cube]
    have no (r : Fin n → Coin) :
        ¬(cubeVal (if (r i).2.2 then (r i).1 else (r i).2.1) ≠ cubeVal (r i).1 ∧
        cubeVal (if (r i).2.2 then (r i).1 else (r i).2.1) ≠ cubeVal (r i).2.1) := by
      cases (r i).2.2 <;> simp
    simp [no,hi]
  · intro ε he acc
    have bn : 0 ≤ 1-blrAcceptProb f := sub_nonneg.mpr (by
      have one x y : (if f x*f y = f (cubeMul x y) then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
      apply (expect_le_expect (fun x _ => (expect_le_expect (fun y _ => one x y)).trans_eq
        (Fintype.expect_const 1))).trans_eq (Fintype.expect_const 1))
    have sn : 0 ≤ pickFail := by rw [sel]; apply expect_nonneg; intro r _; split <;> norm_num
    have mn : 0 ≤ mask := by apply expect_nonneg; intro x _; split <;> norm_num
    dsimp only [fail] at acc
    obtain ⟨S,close⟩ := blr_test hf (show 1-3*(ε/100) ≤ blrAcceptProb f by linarith)
    have maskS : cubeChi n S z = -1 := by
      by_contra ne
      let d x : ℝ := if f x ≠ cubeChi n S x then 1 else 0
      have q x : 1 ≤ (if f x*f (cubeMul x z) ≠ -1 then (1:ℝ) else 0) + d x + d (cubeMul x z) := by
        have mult : cubeChi n S x * cubeChi n S (cubeMul x z) = cubeChi n S z := by
          rw [cubeChi_cubeMul, ← mul_assoc,cubeChi_mul_self,one_mul]
        dsimp only [d]; split_ifs <;> grind
      have h := expect_le_expect (s := univ) (fun x _ => q x)
      simp only [Fintype.expect_const,expect_add_distrib,expect_comp_cubeMul] at h
      change 1 ≤ mask + boolDist f (cubeChi n S) + boolDist f (cubeChi n S) at h; linarith [he.2]
    have non : S.Nonempty := nonempty_iff_ne_empty.mpr (by rintro rfl; norm_num at maskS)
    have sz : S.card = 1 := by
      by_contra ne; have two : 2 ≤ S.card := by have := non.card_pos; omega
      have h := transfer f (cubeChi n S); rw [parity_rej S non, ← sel] at h
      have pow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1) two
      norm_num at pow; linarith [he.2]
    obtain ⟨i,rfl⟩ := card_eq_one.mp sz; refine ⟨i,?_,?_⟩
    · by_contra no; norm_num [z,cubeChi_singleton,no] at maskS
    · rw [show cubeChi n {i} = fun x => cubeVal (x i) from funext (cubeChi_singleton n i)] at close
      exact close.trans (by linarith [he.1])

end BooleanCube
