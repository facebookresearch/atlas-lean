/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped Interval BigOperators

/-- **Uniformly averaging the noise correlation inverts the shifted cube Laplacian.**
Let $f,g$ be arbitrary real-valued functions on $\{-1,1\}^n$. For a correlation $r$, $T_r f(x)$
averages $f$ after independently flipping each bit of $x$ with probability $(1-r)/2$, and
$x^{(i)}$ is $x$ with just bit $i$ flipped. Define $A f(x)=\int_0^1 (T_r f)(x)\,dr$ and
$Lf(x)=\sum_i(f(x)-f(x^{(i)}))/2$. For every subset $S$ of the coordinates, the uniform Walsh
coefficient of $Af$ at $S$ is $\widehat f(S)/(1+|S|)$. Moreover $A$ inverts $I+L$ on both
sides, and $Af$ is the unique solution $g$ of $g+Lg=f$, including the constant mode.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.47, p. 55, gives the Fourier expansion of the cube noise
operator. The uniform correlation integral and its characterization as the two-sided inverse of the
identity plus the sum of coordinate half-differences are proved here. -/
theorem cube_noise_resolvent_integral {n : ℕ} (f : BoolCube n → ℝ) :
    let A := fun (g : BoolCube n → ℝ) x => ∫ r in (0:ℝ)..1,boolNoiseOp r g x
    let B := fun (g : BoolCube n → ℝ) x => g x+∑ i,(g x-g (flipCoord x i))/2
    (∀ S, boolFourierCoeff n (A f) S=boolFourierCoeff n f S/(1+(S.card:ℝ))) ∧
      B (A f)=f ∧ A (B f)=f ∧ ∀ g, B g=f ↔ g=A f := by
  classical
  intro A B
  have avg g x : A g x=∑ S,(boolFourierCoeff n g S/(1+(S.card:ℝ)))*cubeChi n S x := by
    dsimp only [A]; simp_rw [boolNoiseOp_eq_sum]; rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl; intro S _
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,integral_pow]
      simp [add_comm,div_eq_mul_inv,mul_comm,mul_left_comm]
    · intro S _; apply Continuous.intervalIntegrable; fun_prop
  have cfA g S : boolFourierCoeff n (A g) S=boolFourierCoeff n g S/(1+(S.card:ℝ)) := by
    rw [funext (avg g),boolFourierCoeff_sum_mul_cubeChi]
  have sumCf (s : Finset (Fin n)) (h : Fin n → BoolCube n → ℝ) S :
      boolFourierCoeff n (fun x => ∑ i∈s,h i x) S=∑ i∈s,boolFourierCoeff n (h i) S := by
    induction s using Finset.induction_on with
    | empty => simp [boolFourierCoeff_zero]
    | @insert i s hi ih => simp_rw [sum_insert hi,boolFourierCoeff_add,ih]
  have cfB g S : boolFourierCoeff n (B g) S=(1+(S.card:ℝ))*boolFourierCoeff n g S := by
    dsimp only [B]; rw [boolFourierCoeff_add,sumCf]
    have e i : boolFourierCoeff n (fun x => (g x-g (flipCoord x i))/2) S=
        if i∈S then boolFourierCoeff n g S else 0 := by
      simp_rw [div_eq_inv_mul]
      rw [boolFourierCoeff_const_mul,boolFourierCoeff_sub,boolFourierCoeff_comp_flipCoord]
      split_ifs <;> ring
    simp_rw [e]; simp; ring
  have both g : B (A g)=g ∧ A (B g)=g := by
    constructor <;> apply boolFourierCoeff_injective <;> funext S
    · rw [cfB,cfA]; field_simp
    · rw [cfA,cfB]; field_simp
  refine ⟨cfA f,(both f).1,(both f).2,fun g => ⟨fun e => ?_,fun e => e ▸ (both f).1⟩⟩
  exact (both g).2.symm.trans (congrArg A e)

end BooleanCube
