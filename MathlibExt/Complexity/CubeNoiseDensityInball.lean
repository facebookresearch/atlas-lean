/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **The uniform output has a sharp mean-preserving inball for cube-noise deconvolution.**
On a positive-dimensional cube, all centered output perturbations of squared mean norm at
most $b\ge0$ have a nonnegative mean-one inverse after addition to one exactly when
$b((1+r^{-2})^n-1)\le1$. The extremizing perturbation aligns its nonconstant coefficients
with a centered inverse-kernel row, so the bound concerns actual density feasibility.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.20, p. 29, defines a normalized cube density, and
Proposition 2.47, p. 55, gives noise multipliers. The sharp squared-error inball at the uniform
output of a positive-rate cube channel, including the worst perturbation for deconvolution and
its Walsh coefficients, is proved here, not stated in those passages. -/
theorem cube_noise_density_inball {n : ℕ} (hn : 0 < n) (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (b : ℝ) (hb : 0 ≤ b) :
    let C := (1+r⁻¹^2)^n-1
    let safe := fun h : BoolCube n → ℝ => ∃ p : BoolCube n → ℝ,
      (∀ x,0≤p x) ∧ (𝔼 x,p x)=1 ∧ boolNoiseOp r p=(fun x => 1+h x)
    (∀ h,(𝔼 x,h x)=0 → (𝔼 x,h x^2)≤b → safe h) ↔ b*C≤1 := by
  classical
  intro C safe
  let A := (univ : Finset (Finset (Fin n))).erase ∅
  let w := fun S : Finset (Fin n) => r⁻¹^S.card
  have total : (∑ S∈A,w S^2)=C := by
    have e := prod_one_add (s := (univ : Finset (Fin n))) (f := fun _ => r⁻¹^2)
    rw [powerset_univ] at e; simp only [prod_const,card_univ,Fintype.card_fin] at e
    have sum := sum_erase_add univ (fun S : Finset (Fin n) => w S^2) (mem_univ ∅)
    dsimp only [A,w,C] at *
    simp only [card_empty,pow_zero,one_pow] at sum; simp_rw [←pow_mul,Nat.mul_comm 2] at e
    simp_rw [←pow_mul] at sum ⊢; linarith only [sum,e]
  have cp : 0<C := by
    dsimp [C]; apply sub_pos.mpr; apply one_lt_pow₀
    · nlinarith only [sq_pos_of_ne_zero (inv_ne_zero hr.1.ne')]
    · exact hn.ne'
  have inv (h : BoolCube n → ℝ) x : boolNoiseOp r⁻¹ (fun y => 1+h y) x=1+boolNoiseOp r⁻¹ h x := by
    have add (f g : BoolCube n → ℝ) : boolNoiseOp r⁻¹ (fun y => f y+g y) x=
        boolNoiseOp r⁻¹ f x+boolNoiseOp r⁻¹ g x := by
      dsimp only [boolNoiseOp]; simp_rw [mul_add,sum_add_distrib]
    simpa only [boolNoiseOp_const] using add (fun _ => 1) h
  have iff h (zero : (𝔼 x,h x)=0) : safe h ↔ ∀ x,0≤1+boolNoiseOp r⁻¹ h x := by
    constructor
    · rintro ⟨p,hp,_,eq⟩ x; have z := congrArg (boolNoiseOp r⁻¹) eq
      rw [boolNoiseOp_boolNoiseOp,inv_mul_cancel₀ hr.1.ne',boolNoiseOp_one] at z
      rw [←inv,←z]; exact hp x
    · intro pos; refine ⟨_,fun x => inv h x ▸ pos x,?_,?_⟩
      · rw [expect_boolNoiseOp,expect_add_distrib,Fintype.expect_const,zero]; ring
      · rw [boolNoiseOp_boolNoiseOp,mul_inv_cancel₀ hr.1.ne',boolNoiseOp_one]
  have spec h (zero : (𝔼 x,h x)=0) x : boolNoiseOp r⁻¹ h x=
      ∑ S∈A,boolFourierCoeff n h S*(w S*cubeChi n S x) := by
    have cz := (expect_eq_boolFourierCoeff_empty _).symm.trans zero
    rw [boolNoiseOp_eq_sum,←sum_erase_add _ _ (mem_univ ∅),cz]
    simp only [mul_zero,zero_mul,add_zero]
    exact sum_congr rfl fun S _ => by dsimp [w]; ring
  constructor
  · intro all; let c := fun S : Finset (Fin n) => if S=∅ then 0 else -(sqrt (b/C))*w S
    let h := fun x => ∑ S,c S*cubeChi n S x
    have co S : boolFourierCoeff n h S=c S := boolFourierCoeff_sum_mul_cubeChi ..
    have zero : (𝔼 x,h x)=0 := by rw [expect_eq_boolFourierCoeff_empty,co]; simp [c]
    have sq := sq_sqrt (div_nonneg hb cp.le)
    have norm : (𝔼 x,h x^2)=b := by
      rw [expect_sq_eq_sum_boolFourierCoeff_sq,←sum_erase_add _ _ (mem_univ ∅),co]
      norm_num only [c,ite_true,zero_pow,add_zero]
      change (∑ S∈A,boolFourierCoeff n h S^2)=b; calc
        _ = ∑ S∈A,(b/C)*w S^2 := sum_congr rfl fun S hs => by
          rw [co]; simp [c,ne_of_mem_erase hs,mul_pow,sq]
        _ = b := by rw [←mul_sum,total,div_mul_cancel₀ _ cp.ne']
    let x : BoolCube n := fun _ => true
    have e := (iff h zero).mp (all h zero norm.le) x; rw [spec h zero] at e
    have sum : (∑ S∈A,boolFourierCoeff n h S*(w S*cubeChi n S x))= -sqrt (b/C)*C := by
      calc
        _ = ∑ S∈A,-sqrt (b/C)*w S^2 := sum_congr rfl fun S hs => by
          rw [co]; simp [c,ne_of_mem_erase hs,x,cubeChi]; ring
        _ = _ := by rw [←mul_sum,total]
    rw [sum] at e; have id : (sqrt (b/C)*C)^2=b*C := by rw [mul_pow,sq]; field_simp
    have pos := mul_nonneg (by linarith only [e] : 0≤1-sqrt (b/C)*C)
      (by positivity : 0≤1+sqrt (b/C)*C)
    nlinarith only [id,pos]
  · intro budget h zero norm; apply (iff h zero).mpr; intro x
    rw [spec h zero]; have cs := sum_mul_sq_le_sq_mul_sq A (fun S => boolFourierCoeff n h S)
      (fun S => w S*cubeChi n S x)
    have row : (∑ S∈A,(w S*cubeChi n S x)^2)=C := by
      simp_rw [mul_pow,sq (cubeChi n _ x),cubeChi_mul_self,mul_one]; exact total
    have le : (∑ S∈A,boolFourierCoeff n h S^2)≤b :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _)).trans
        ((expect_sq_eq_sum_boolFourierCoeff_sq h).symm ▸ norm)
    rw [row] at cs; nlinarith only [cs,mul_le_mul_of_nonneg_right le cp.le,budget]

end BooleanCube
