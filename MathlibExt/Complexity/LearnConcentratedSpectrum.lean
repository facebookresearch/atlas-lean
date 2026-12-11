/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeSpectral
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma avg_cons {A : Type*} [Fintype A] {m : ℕ} (g : (Fin (m + 1) → A) → ℝ) :
    (𝔼 s, g s) = 𝔼 x : A, 𝔼 t : Fin m → A, g (Fin.cons x t) := by
  let e := Fin.consEquiv (fun _ : Fin (m + 1) => A)
  rw [Fintype.expect_equiv e.symm g (fun z => g (e z)) (fun x => by simp),
    ← univ_product_univ,expect_product]; rfl

private lemma moments {A : Type*} [Fintype A] [Nonempty A] (z : A → ℝ)
    (hz : (𝔼 x, z x) = 0) (m : ℕ) :
    (𝔼 s : Fin m → A, ∑ i, z (s i)) = 0 ∧
      (𝔼 s : Fin m → A, (∑ i, z (s i))^2) = m * 𝔼 x, z x ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    constructor
    · rw [avg_cons]; simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,expect_add_distrib,
        Fintype.expect_const,ih.1,add_zero,hz]
    · rw [avg_cons]; simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,add_sq,
        expect_add_distrib,Fintype.expect_const, ← mul_expect,ih.1,ih.2,mul_zero,add_zero]
      push_cast; ring

/-- **Learning from a supplied spectral support.** Let $f$ label the uniform $n$-bit cube by
signs. A parity indexed by $S$ multiplies the input signs in $S$; its coefficient is the mean
of that parity times the label. Suppose the sum of squared coefficients outside a given
frequency family $F$ is at most $\varepsilon/2$, with $\varepsilon>0$. Use $m>0$ independent
uniform examples to estimate every coefficient in $F$ by its sample mean. Predict the sign
of their weighted parity sum, breaking ties positively. If $m\varepsilon\ge20|F|$, the chance
that its fraction of wrong predictions exceeds $\varepsilon$ is at most $1/10$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, §3.4, Theorem 3.29, pp. 79–81. The source gives a polynomial-time learner once
the frequency family is known. The explicit shared-sample bound $m\varepsilon\ge20|F|$ is derived
here; no time bound for finding $F$ is asserted. -/
theorem learn_concentrated_spectrum {n m : ℕ} (hm : 0 < m) (F : Finset (Finset (Fin n)))
    (f : BoolCube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1) {ε : ℝ} (hp : 0 < ε)
    (tail : (∑ S ∈ Fᶜ, boolFourierCoeff n f S ^ 2) ≤ ε / 2) (count : 20 * (F.card : ℝ) ≤ m * ε) :
    let sample := fun (s : Fin m → BoolCube n) S => 𝔼 j, f (s j) * cubeChi n S (s j)
    let score := fun s x => ∑ S ∈ F, sample s S * cubeChi n S x
    let risk := fun s => boolDist f (fun x => if 0 ≤ score s x then 1 else -1)
    (𝔼 s, if ε < risk s then (1:ℝ) else 0) ≤ 1/10 := by
  classical
  intro sample score risk
  let a := boolFourierCoeff n f
  let sqerr s := ∑ S ∈ F, (a S - sample s S)^2
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have variance S : (𝔼 s : Fin m → BoolCube n, (a S - sample s S)^2) ≤ 1/m := by
    let h x := f x * cubeChi n S x
    let z x := h x - a S
    have ez : (𝔼 x, z x) = 0 := by simp only [z,expect_sub_distrib,Fintype.expect_const,
      h, ← boolFourierCoeff_eq_expect,a,sub_self]
    have sq x : h x ^ 2 = 1 := by rcases sign x with q|q <;>
      rcases cubeChi_eq_one_or_neg_one S x with r|r <;> simp [h,q,r]
    have vz : (𝔼 x, z x ^ 2) ≤ 1 := by
      simp only [z,sub_sq,sq,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,
        ← expect_mul, ← mul_expect,h, ← boolFourierCoeff_eq_expect,a]; nlinarith [sq_nonneg (a S)]
    have v s : (a S - sample s S)^2 = (∑ i, z (s i))^2 / (m:ℝ)^2 := by
      dsimp only [z,sample,h]; rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,sum_sub_distrib]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp; ring
    simp_rw [v]; rw [← expect_div,(moments z ez m).2]; field_simp; nlinarith
  have err s : risk s ≤ (∑ S ∈ Fᶜ, a S ^ 2) + sqerr s := by
    let pred (x : BoolCube n) : ℝ := if 0 ≤ score s x then 1 else -1
    have ps x : pred x = 1 ∨ pred x = -1 := by unfold pred; split <;> simp
    have sg x : 0 ≤ pred x * score s x := by
      unfold pred; split <;> rename_i h
      · simpa using h
      · simpa using le_of_not_ge h
    apply (boolDist_le_expect_sq_sub (g := score s) sign ps sg).trans
    rw [expect_sq_eq_sum_boolFourierCoeff_sq]
    have repr : score s = fun x => ∑ S, (if S ∈ F then sample s S else 0) * cubeChi n S x := by
      funext x; simp [score,ite_mul]
    simp only [boolFourierCoeff_sub,repr,boolFourierCoeff_sum_mul_cubeChi]; unfold sqerr
    rw [← sum_add_sum_compl F (fun S => (a S - (if S ∈ F then sample s S else 0))^2)]
    rw [add_comm]; apply le_of_eq; congr 1 <;> apply sum_congr rfl <;> intro S hS
    · simp [show S ∉ F from mem_compl.mp hS,a]
    · simp [hS,a]
  have point s : (ε/2)*(if ε < risk s then (1:ℝ) else 0) ≤ sqerr s := by
    split_ifs with bad
    · have := err s; change (∑ S ∈ Fᶜ, a S ^ 2) ≤ ε/2 at tail; linarith
    · simp only [mul_zero]; exact sum_nonneg fun S _ => sq_nonneg _
  have b := expect_le_expect (s := univ) (fun s _ => point s)
  rw [← mul_expect] at b
  have av : (𝔼 s, sqerr s) ≤ (F.card:ℝ)/m := by
    simp only [sqerr,expect_sum_comm]
    exact (sum_le_sum (s := F) fun S _ => variance S).trans_eq (by simp [div_eq_mul_inv])
  have sm : (F.card:ℝ)/m ≤ ε/20 := (div_le_iff₀ mp).mpr (by linarith)
  have l := b.trans (av.trans sm); nlinarith only [l,hp]

end BooleanCube
