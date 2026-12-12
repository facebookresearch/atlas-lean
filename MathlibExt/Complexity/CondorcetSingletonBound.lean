/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators
private abbrev α (z : Fin 6) := decide (3≤z.val)
private abbrev β (z : Fin 6) := decide (z.val=1 ∨ z.val=2 ∨ z.val=5)
private abbrev γ (z : Fin 6) := decide (z.val=0 ∨ z.val=2 ∨ z.val=4)
private noncomputable def bitFactor (g : Fin 6 → Bool) (p : Prop) [Decidable p] (z : Fin 6) : ℝ :=
  if p then cubeVal (g z) else 1
private lemma kernel (g h : Fin 6 → Bool)
    (pair : ∀ (u v : Bool), (∑ z : Fin 6, bitFactor g u z * bitFactor h v z) / 6 =
      if u = v then (if u then -1 / 3 else 1) else 0)
    {n : ℕ} (S T : Finset (Fin n)) :
    (𝔼 z : Fin n → Fin 6,cubeChi n S (g ∘ z)*cubeChi n T (h ∘ z)) =
      if S=T then (-1/3:ℝ)^S.card else 0 := by
  classical
  have repr (G : Fin 6 → Bool) (U : Finset (Fin n)) (z : Fin n → Fin 6) :
      cubeChi n U (G ∘ z)=∏ i,bitFactor G (decide (i∈U)) (z i) := by
    simp [cubeChi,bitFactor]
  rw [Fintype.expect_eq_sum_div_card]; simp_rw [repr, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => bitFactor g (decide (i∈S)) z *bitFactor h (decide (i∈T)) z)]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (6:ℝ)^n=∏ _ : Fin n,(6:ℝ) by simp, ← prod_div_distrib]; simp_rw [pair]
  split_ifs with eq
  · subst T; simp [div_pow]
  · obtain ⟨i,ne⟩ : ∃ i,decide (i∈S)≠decide (i∈T) := by
      by_contra! same; apply eq; ext i; simpa using same i
    apply prod_eq_zero (mem_univ i); simp [ne]
private lemma correlate {n} (f : BoolCube n → ℝ) (g h : Fin 6 → Bool)
    (test : ∀ u v : Bool, (∑ z : Fin 6, bitFactor g u z * bitFactor h v z) / 6 =
      if u = v then (if u then -1 / 3 else 1) else 0) :
    (𝔼 z : Fin n → Fin 6,f (g ∘ z)*f (h ∘ z))=boolNoiseStab (-1/3) f := by
  classical
  let c := boolFourierCoeff n f
  have point z : f (g ∘ z)*f (h ∘ z)=
      ∑ S,∑ T,(c S*c T)*(cubeChi n S (g ∘ z)*cubeChi n T (h ∘ z)) := by
    rw [← sum_boolFourierCoeff_mul_cubeChi f (g ∘ z), ← sum_boolFourierCoeff_mul_cubeChi f (h ∘ z)]
    simp_rw [sum_mul,mul_sum]; apply sum_congr rfl; intro S _; apply sum_congr rfl; intro T _; ring
  simp_rw [point,expect_sum_comm, ← mul_expect,kernel g h test]; rw [boolNoiseStab_eq_sum]
  apply sum_congr rfl; intro S _; simp [mul_ite,sq,c,mul_comm ]

/-- **Winning a three-way pairwise election requires first-level Fourier weight.**
Each voter independently selects one of the six strict rankings uniformly. Encode the
comparisons $A>B,B>C,C>A$ by the six bit triples $001,010,011,100,101,110$. Use the same
Boolean rule $f$ on each column. The probability that one candidate wins both its contests
is at most $7/9+(2/9)W_1$, where $W_1$ sums the squared singleton coefficients of the
sign encoding of $f$. No symmetry or unanimity assumption on $f$ is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Corollary 2.59, p. 60, with the impartial-culture ballot model and the
winner criterion (2.8), p. 59. -/
theorem condorcet_singleton_bound {n : ℕ} (f : BoolCube n → Bool) :
    let win := fun z : Fin n → Fin 6 =>
      let a := f (fun i => decide (3 ≤ (z i).val))
      let b := f (fun i => decide ((z i).val = 1 ∨ (z i).val = 2 ∨ (z i).val = 5))
      let c := f (fun i => decide ((z i).val = 0 ∨ (z i).val = 2 ∨ (z i).val = 4))
      if (a && !c) || (b && !a) || (c && !b) then (1 : ℝ) else 0
    (𝔼 z, win z) ≤ 7/9 + (2/9)*∑ S : Finset (Fin n) with S.card = 1,
      (boolFourierCoeff n (cubeVal ∘ f) S)^2 := by
  classical
  intro win; let F := cubeVal ∘ f
  have ballot (a b c : Bool) : (if (a && !c) || (b && !a) || (c && !b) then (1:ℝ) else 0)=
      3/4-(cubeVal a*cubeVal b+cubeVal b*cubeVal c+cubeVal c*cubeVal a)/4 := by
    cases a <;> cases b <;> cases c <;> norm_num
  have corr (g h : Fin 6 → Bool) (H : (g=α ∧ h=β) ∨ (g=β ∧ h=γ) ∨ (g=γ ∧ h=α)) :
      (𝔼 z : Fin n → Fin 6,F (g ∘ z)*F (h ∘ z))=boolNoiseStab (-1/3) F := by
    apply correlate; intro u v; rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      cases u <;> cases v <;> norm_num [Fin.sum_univ_succ,bitFactor,α,β,γ,cubeVal]
  have eq : (𝔼 z,win z)=3/4-3/4*boolNoiseStab (-1/3) F := by
    dsimp only [win]; simp_rw [ballot]; simp only [expect_sub_distrib,Fintype.expect_const,
      ← expect_div,expect_add_distrib]
    change 3/4-((𝔼 z : Fin n → Fin 6,F (α ∘ z)*F (β ∘ z))+
      (𝔼 z : Fin n → Fin 6,F (β ∘ z)*F (γ ∘ z))+(𝔼 z : Fin n → Fin 6,F (γ ∘ z)*F (α ∘ z)))/4=_
    rw [corr α β (Or.inl ⟨rfl,rfl⟩),corr β γ (Or.inr (Or.inl ⟨rfl,rfl⟩)),
      corr γ α (Or.inr (Or.inr ⟨rfl,rfl⟩))]; ring
  let w S := (boolFourierCoeff n F S)^2
  have total : (∑ S,w S)=1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
    have h x : F x^2=1 := by cases e : f x <;> simp [F,e]
    simp_rw [h]; simp
  have coeff (k : ℕ) : (if k=1 then (-1/3:ℝ) else -1/27) ≤ (-1/3:ℝ)^k := by
    rcases k with _|k; · norm_num
    rcases k with _|k; · norm_num
    rcases k with _|k; · norm_num
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/3) (by norm_num) (by omega : 3≤k+3)
    have b := neg_abs_le ((-1/3:ℝ)^(k+3)); rw [abs_pow] at b
    norm_num at h b ⊢; linarith
  have H := sum_le_sum (s := univ) fun (S : Finset (Fin n)) _ =>
    mul_le_mul_of_nonneg_right (coeff S.card) (sq_nonneg (boolFourierCoeff n F S))
  have piece S : (if S.card=1 then (-1/3:ℝ) else -1/27)*w S=
      (-1/27)*w S-(8/27)*(if S.card=1 then w S else 0) := by
    split_ifs <;> ring
  rw [← boolNoiseStab_eq_sum] at H
  change (∑ S,(if S.card=1 then (-1/3:ℝ) else -1/27)*w S)≤boolNoiseStab (-1/3) F at H
  simp_rw [piece] at H; rw [sum_sub_distrib, ← mul_sum, ← mul_sum,total, ← sum_filter] at H
  rw [eq]; change _≤7/9+2/9*(∑ S with S.card=1,w S); linarith only [H]

end BooleanCube
