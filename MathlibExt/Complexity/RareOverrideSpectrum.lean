/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Real Finset Filter
open scoped BigOperators Topology

/-- **A rare override attains a logarithmic correction to first-level Fourier mass.**
Keep the first of $k+1$ sign bits unless the other $k$ are all positive; in that case
output $+1$. Writing $t=2^{-k}$, the first singleton coefficient is $1-t$ and each
other singleton coefficient is $t$. The total first-level energy equals
$1-2t+t^2(1+\ln(1/t)/\ln 2)$. Thus the logarithmic correction persists along $t\to0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.36, p. 138, which asks for a sequence showing the logarithmic
correction to the near-dictator bound is necessary. The rare-subcube construction, its exact
coefficients and the conversion to the natural logarithm are proved here. -/
theorem rare_override_spectrum :
    let t := fun k : ℕ => (1/2:ℝ)^k
    Tendsto t atTop (𝓝 0) ∧ ∀ k : ℕ,
      let f := fun x : BoolCube (k+1) => if ∀ i : Fin k, x i.succ = true then 1 else cubeVal (x 0)
      boolFourierCoeff (k+1) f {0} = 1-t k ∧
        (∀ i : Fin k, boolFourierCoeff (k+1) f {i.succ} = t k) ∧
          (∑ i : Fin (k+1), boolFourierCoeff (k+1) f {i} ^ 2) =
            1-2*t k+(t k)^2*(1+log (1/t k)/log 2) := by
  intro t; refine ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),?_⟩
  intro k f
  let z : BoolCube (k+1) := Fin.cons false (fun _ => true)
  have point x : f x = cubeChi (k+1) {0} x + (if x=z then 2 else 0) := by
    by_cases h : ∀ i : Fin k,x i.succ=true
    · cases e : x 0
      · have hx : x=z := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [z,e,h]
        norm_num [f,hx,z]
      · have hx : x≠z := fun eq => by simpa [z,e] using congrFun eq 0
        simp [f,h,e,hx]
    · have hx : x≠z := by rintro rfl; exact h (fun _ => rfl)
      simp [f,h,hx]
  have co (i : Fin (k+1)) : boolFourierCoeff (k+1) f {i}=
      (if (0 : Fin (k+1))=i then 1 else 0)+t k*cubeVal (z i) := by
    rw [funext point,boolFourierCoeff_add,boolFourierCoeff_cubeChi,
      boolFourierCoeff_eq_sum_div_two_pow]
    simp only [singleton_inj,cubeChi_singleton,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    dsimp [t]; rw [div_pow,pow_succ]; field_simp; simp
  have a : boolFourierCoeff (k+1) f {0}=1-t k := by rw [co]; simp [z]; ring
  have b (i : Fin k) : boolFourierCoeff (k+1) f {i.succ}=t k := by
    rw [co]; simp [z,i.succ_ne_zero.symm]
  refine ⟨a,b,?_⟩; rw [Fin.sum_univ_succ,a]; simp_rw [b]
  have logt : log (1/t k)=(k:ℝ)*log 2 := by simp [t,log_pow]
  rw [logt]; simp; field_simp [ne_of_gt (log_pos (by norm_num : (1:ℝ)<2))]; ring

end BooleanCube
