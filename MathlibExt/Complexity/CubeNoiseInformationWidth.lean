/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The next Walsh multiplier prices recovery from a fixed number of linear measurements.**
Represent a real cube table by its Walsh coefficients, with the sum of their squares at most
one. The target is the table after noise of correlation $0<r<1$, and squared error is summed
in coefficient space (equivalently the mean squared site error). List $k$ retained modes and
one further mode so that none of the retained multipliers is smaller than the last and no
omitted one is larger. Among all $k$ real linear observations and all decoding rules, the
least uniform squared-error guarantee is the square of that last multiplier.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.47, p. 55, diagonalizes the noise operator in parity
coordinates. The sharp worst-case squared reconstruction loss with a fixed number of linear
measurements and an arbitrary decoder is proved here. -/
theorem cube_noise_information_width {n k : ℕ} (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (l : Fin (k + 1) ↪ Finset (Fin n)) :
    let I := Finset (Fin n); let M := fun S : I => r^S.card
    let cut := M (l (Fin.last k)); let kept := fun S => ∃ j : Fin k,l j.castSucc=S
    (∀ j,cut≤M (l j)) → (∀ S,¬kept S → M S≤cut) →
      let E := fun h : I → ℝ => ∑ S,h S^2
      let loss := fun (h y : I → ℝ) => ∑ S,(M S*h S-y S)^2
      (∀ (h : I → ℝ) S, boolFourierCoeff n (boolNoiseOp r (fun x => ∑ T,h T*cubeChi n T x)) S=
        M S*h S) ∧
        IsLeast {B : ℝ | ∃ (L : (I → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (D : (Fin k → ℝ) → I → ℝ),
          ∀ h,E h≤1 → loss h (D (L h))≤B} (cut^2) := by
  classical
  intro I M cut kept high low E loss
  refine ⟨fun h S => by rw [boolFourierCoeff_boolNoiseOp,boolFourierCoeff_sum_mul_cubeChi],?_⟩
  have nn S : 0≤M S := pow_nonneg hr.1.le _
  let obs : (I → ℝ) →ₗ[ℝ] (Fin k → ℝ) := {
    toFun := fun h j => h (l j.castSucc)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let D := fun (a : Fin k → ℝ) S => if h : kept S then M S*a (Classical.choose h) else 0
  constructor
  · refine ⟨obs,D,fun h eh => ?_⟩
    have bound S : (M S*h S-D (obs h) S)^2≤cut^2*h S^2 := by
      dsimp only [D]; split_ifs with ok
      · change (M S*h S-M S*h (l (Classical.choose ok).castSucc))^2≤_
        rw [Classical.choose_spec ok,sub_self,zero_pow (by decide : 2≠0)]; positivity
      · rw [sub_zero,mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nn S) (low S ok) _) (sq_nonneg _)
    exact (sum_le_sum (fun S _ => bound S)).trans (by
      rw [←mul_sum]
      simpa [E] using mul_le_mul_of_nonneg_left eh (sq_nonneg cut))
  · rintro B ⟨L,D,bound⟩
    let emb : (Fin (k+1) → ℝ) →ₗ[ℝ] (I → ℝ) := {
      toFun := fun c S => ∑ j,if l j=S then c j else 0
      map_add' := fun c d => by funext S; simp [ite_add_zero,sum_add_distrib]
      map_smul' := fun a c => by funext S; simp [mul_ite, mul_sum] }
    have ker : LinearMap.ker (L.comp emb)≠⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
    obtain ⟨c,hc,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
    obtain ⟨j,jj⟩ := Function.ne_iff.mp ne; let g := emb c
    have atIndex i : g (l i)=c i := by
      change (∑ j,if l j=l i then c j else 0)=_; simp [l.injective.eq_iff]
    have pos : 0<E g := sum_pos' (fun S _ => sq_nonneg _)
      ⟨l j,mem_univ _,by rw [atIndex]; exact sq_pos_of_ne_zero jj⟩
    let t := (Real.sqrt (E g))⁻¹; let h := t • g
    have unit : E h=1 := by
      change (∑ S,(t*g S)^2)=1; simp_rw [mul_pow,←mul_sum]; change t^2*E g=1
      dsimp only [t]; rw [inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
    have unseen : L h=0 := by
      change L (t • emb c)=0; rw [map_smul,show L (emb c)=0 from hc,smul_zero]
    have target : cut^2≤∑ S,(M S*h S)^2 := by
      calc
        cut^2=cut^2*E h := by rw [unit,mul_one]
        _=∑ S,cut^2*h S^2 := by rw [←mul_sum]
        _≤_ := by
          apply sum_le_sum; intro S _; rw [mul_pow]; by_cases e : ∃ j,l j=S
          · obtain ⟨i,rfl⟩ := e
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nn _) (high i) _) (sq_nonneg _)
          · have z : g S=0 := by change (∑ i,if l i=S then c i else 0)=0; simp [not_exists.mp e]
            change _*(t*g S)^2≤_*(t*g S)^2; simp [z]
    have neg : E (-h)=1 := by simpa [E] using unit
    have p := bound h unit.le; have q := bound (-h) neg.le
    rw [unseen] at p; rw [map_neg,unseen,neg_zero] at q
    have identity : loss h (D 0)+loss (-h) (D 0)=2*(∑ S,(M S*h S)^2)+2*E (D 0) := by
      dsimp only [loss,E]; simp_rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl; intro S _; simp only [Pi.neg_apply]; ring
    have nnD : 0≤E (D 0) := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [p,q,identity,target,nnD]

end BooleanCube
