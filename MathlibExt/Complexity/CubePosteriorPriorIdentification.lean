/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Posterior bit means at one interior noise rate determine the whole clean cube law.**
Let the input have any nonnegative density of fair-cube mean one, and pass it through
independent bit noise of correlation $0<r<1$. Write $Q(y)$ for the output density and
$m_i(y)$ for the posterior mean of the clean coordinate sign. The likelihood ratio of the
neighbor obtained by flipping $i$ to $y$ is $(1+r^2-2r y_i m_i(y))/(1-r^2)$, where $y_i$
is the observed sign. Equality of all posterior bit means is equivalent to equality of priors.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.47, p. 55, gives the diagonal action of bit noise. The
neighbor likelihood identity for posterior coordinate means, and identification of an arbitrary
input density from those means at a single strictly interior positive rate, are proved here. -/
theorem cube_posterior_prior_identification {n : ℕ} (r : ℝ) (rate : r ∈ Set.Ioo (0 : ℝ) 1) :
    let den := fun p : BoolCube n → ℝ => (∀ x,0≤p x) ∧ (𝔼 x,p x)=1
    let Q := fun p : BoolCube n → ℝ => boolNoiseOp r p
    let m := fun p (i : Fin n) y => boolNoiseOp r (fun x => cubeVal (x i)*p x) y/Q p y
    (∀ p,den p → ∀ y,0<Q p y ∧ ∀ i,Q p (flipCoord y i)/Q p y=
      (1+r^2-2*r*cubeVal (y i)*m p i y)/(1-r^2)) ∧
      ∀ p q,den p → den q → ((∀ i y,m p i y=m q i y) ↔ p=q) := by
  classical
  intro den Q m
  let k := fun (x y : BoolCube n) (i : Fin n) => (1+r*cubeVal (y i)*cubeVal (x i))/2
  have kp x y i : 0<k x y i := by
    dsimp only [k]; cases x i <;> cases y i <;> simp <;> linarith only [rate.1,rate.2]
  have pos p (ok : den p) y : 0<Q p y := by
    obtain ⟨x,hx⟩ : ∃ x,0<p x := by
      by_contra! h; have eq x := le_antisymm (h x) (ok.1 x)
      have v := ok.2; simp only [eq,Fintype.expect_const] at v; norm_num at v
    exact sum_pos' (fun z _ => mul_nonneg (prod_pos fun i _ => kp z y i).le (ok.1 z))
      ⟨x,mem_univ _,mul_pos (prod_pos fun i _ => kp x y i) hx⟩
  have step x y i : (1-r^2)*(∏ j,k x (flipCoord y i) j)=
      (1+r^2-2*r*cubeVal (y i)*cubeVal (x i))*(∏ j,k x y j) := by
    have e : (∏ j∈univ.erase i,k x (flipCoord y i) j)=∏ j∈univ.erase i,k x y j := by
      apply prod_congr rfl; intro j hj; dsimp only [k]
      rw [flipCoord_apply_of_ne _ (ne_of_mem_erase hj)]
    rw [←mul_prod_erase univ _ (mem_univ i),←mul_prod_erase univ (k x y) (mem_univ i),e]
    dsimp only [k]; rw [flipCoord_apply_self,cubeVal_not]; cases x i <;> cases y i <;> simp <;> ring
  have odds p (ok : den p) y i : Q p (flipCoord y i)/Q p y=
      (1+r^2-2*r*cubeVal (y i)*m p i y)/(1-r^2) := by
    have val : (1-r^2)*Q p (flipCoord y i)=(1+r^2)*Q p y-
        2*r*cubeVal (y i)*boolNoiseOp r (fun x => cubeVal (x i)*p x) y := by
      change (1-r^2)*(∑ x,(∏ j,k x (flipCoord y i) j)*p x)=_
      dsimp only [Q,boolNoiseOp]; change _=(1+r^2)*(∑ x,(∏ j,k x y j)*p x)-
        2*r*cubeVal (y i)*(∑ x,(∏ j,k x y j)*(cubeVal (x i)*p x))
      simp_rw [mul_sum]; rw [←sum_sub_distrib]; apply sum_congr rfl; intro x _
      linear_combination p x*step x y i
    have h := (pos p ok y).ne'
    have v : 1-r^2≠0 := by
      nlinarith only [mul_pos (sub_pos.mpr rate.2) (by linarith only [rate.1] : 0<1+r)]
    dsimp only [m]; field_simp [h,v]; linear_combination val
  refine ⟨fun p ok y => ⟨pos p ok y,odds p ok y⟩,?_⟩
  intro p q hp hq; constructor
  · intro same; let a := fun x => Q p x/Q q x
    have inv i x : a (flipCoord x i)=a x := by
      have eq := (odds p hp x i).trans ((same i x) ▸ (odds q hq x i).symm)
      dsimp only [a]; apply (div_eq_div_iff (pos q hq _).ne' (pos q hq _).ne').mpr
      rw [mul_comm (Q p x)]; exact (div_eq_div_iff (pos p hp _).ne' (pos q hq _).ne').mp eq
    have cf S (ns : S≠∅) : boolFourierCoeff n a S=0 := by
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ns
      have eq := expect_comp_flipCoord (fun x => a x*cubeChi n S x) i
      simp_rw [inv,cubeChi_flipCoord,ite_eq_left hi,mul_neg,expect_neg_distrib] at eq
      rw [boolFourierCoeff_eq_expect]; linarith only [eq]
    have const x : a x=boolFourierCoeff n a ∅ := by
      rw [←sum_boolFourierCoeff_mul_cubeChi a x,sum_eq_single ∅]; · simp
      · intro S _ ns; rw [cf S ns,zero_mul]
      · simp
    have mult x := (div_eq_iff (pos q hq x).ne').mp (const x)
    have norm : (𝔼 x,Q p x)=1 := (expect_boolNoiseOp ..).trans hp.2
    have normq : (𝔼 x,Q q x)=1 := (expect_boolNoiseOp ..).trans hq.2
    have one : boolFourierCoeff n a ∅=1 := by simpa only [mult,←mul_expect,normq,mul_one] using norm
    have eq : Q p=Q q := funext fun x => by rw [mult,one,one_mul]
    apply boolFourierCoeff_injective; funext S
    have hs := congrArg (fun g => boolFourierCoeff n g S) eq
    simp only [Q,boolFourierCoeff_boolNoiseOp] at hs
    exact mul_left_cancel₀ (pow_ne_zero _ rate.1.ne') hs
  · rintro rfl i y; rfl

end BooleanCube
