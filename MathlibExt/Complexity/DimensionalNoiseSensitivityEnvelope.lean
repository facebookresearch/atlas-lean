/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Set
open scoped BigOperators

/-- **The sharp noise-sensitivity bound in fixed dimension changes at independent noise.**
On $n>0$ bits and at flip probability $0\le d\le1$, the maximum sensitivity of a sign rule
is $(1-(1-2d)^n)/2$ for $d\le1/2$, and $d$ for $d\ge1/2$. Full parity and a single bit
respectively attain these branches. In particular every such rule has sensitivity at most
$nd$, a modulus uniform over classes of bounded dimension.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.34, p. 138, asks for the nδ upper bound and uniform noise
stability for bounded input length. The exact extremal value on each positive dimension and its
parity and dictator witnesses on the two sides of δ=1/2 are proved here. -/
theorem dimensional_noise_sensitivity_envelope {n : ℕ} (hn : 0 < n) (d : ℝ)
    (hd : d ∈ Icc (0 : ℝ) 1) :
    let r := 1-2*d
    let ns := fun f : BoolCube n → ℝ => (1-boolNoiseStab r f)/2
    let M := if d ≤ 1/2 then (1-r^n)/2 else d
    IsGreatest {v | ∃ f : BoolCube n → ℝ, (∀ x, f x=1 ∨ f x= -1) ∧ ns f=v} M ∧ M ≤ n*d := by
  classical
  intro r ns M
  have range : r∈Icc (-1:ℝ) 1 := ⟨by dsimp [r]; linarith [hd.2],by dsimp [r]; linarith [hd.1]⟩
  let t := if d≤1/2 then r^n else r
  have lower (S : Finset (Fin n)) : t ≤ r^S.card := by
    dsimp [t]; split_ifs with h
    · apply pow_le_pow_of_le_one (by dsimp [r]; linarith) range.2; simpa using S.card_le_univ
    · have neg : r≤0 := by dsimp [r]; linarith
      cases hcard : S.card with
      | zero => simpa using range.2
      | succ k =>
        have ar : |r|≤1 := abs_le.mpr range
        have b := mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg r) ar (n := k)) (abs_nonneg r)
        rw [←pow_succ,one_mul,←abs_pow,abs_of_nonpos neg] at b
        simpa only [neg_neg] using (abs_le.mp b).1
  have witness S : ns (cubeChi n S)=(1-r^S.card)/2 := by
    dsimp [ns]; rw [boolNoiseStab_eq_sum]; simp [boolFourierCoeff_cubeChi]
  have em : M=(1-t)/2 := by dsimp [M,t,r]; split_ifs <;> ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · by_cases h : d ≤ (1/2:ℝ)
    · exact ⟨cubeChi n univ,cubeChi_eq_one_or_neg_one _,by
        rw [witness]; simp only [M,ite_eq_left h,card_univ,Fintype.card_fin]⟩
    · let j : Fin n := ⟨0,hn⟩
      exact ⟨cubeChi n {j},cubeChi_eq_one_or_neg_one _,by
        rw [witness]; simp only [M,ite_eq_right h,Finset.card_singleton,pow_one,r]; ring⟩
  · rintro v ⟨f,hf,rfl⟩
    have mass : (∑ S,boolFourierCoeff n f S^2)=1 := by
      rw [←expect_sq_eq_sum_boolFourierCoeff_sq]
      have e x : f x^2=1 := by rcases hf x with h|h <;> norm_num [h]
      simp_rw [e,Fintype.expect_const]
    have b : t*1 ≤ boolNoiseStab r f := by
      rw [←mass,mul_sum,boolNoiseStab_eq_sum]
      exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (lower S) (sq_nonneg _)
    dsimp only [ns]; rw [em]; linarith
  · dsimp [M]; split_ifs with h
    · have b := one_add_mul_le_pow (show -2 ≤ -(2*d) by linarith [hd.2]) n
      dsimp only [r]; simp only [←sub_eq_add_neg] at b; linarith
    · have one : (1:ℝ) ≤ n := by exact_mod_cast hn
      simpa using mul_le_mul_of_nonneg_right one hd.1

end BooleanCube
