/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
public import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Filter
open scoped BigOperators Topology

/-- **Cube convolution powers have at most two pointwise limits along the two parities of time.**
For a cube density $p$, write $c_S$ for its Walsh coefficients. Even powers tend to the table
with coefficient one where $|c_S|=1$ and zero elsewhere; the odd limit retains $c_S$ there
instead. The full sequence converges at every input exactly when no coefficient equals $-1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 1.27, p. 30, states the coefficient multiplication rule for
convolution, and Exercise 6.4, p. 164, asks about bias under convolution powers. The two
subsequential limits, pointwise and in coefficients, and the exact criterion for convergence of
the unsplit sequence are proved here for probability densities. -/
theorem cube_convolution_power_limits {n : ℕ} (p : BoolCube n → ℝ) (pos : ∀ x, 0 ≤ p x)
    (mass : (𝔼 x, p x) = 1) :
    let c := boolFourierCoeff n p
    let P := fun j : ℕ => Nat.rec (motive := fun _ => BoolCube n → ℝ) p (fun _ f => boolConv f p) j
    let A := fun x => ∑ S : Finset (Fin n),(if |c S|=1 then (1:ℝ) else 0)*cubeChi n S x
    let B := fun x => ∑ S : Finset (Fin n),(if |c S|=1 then c S else 0)*cubeChi n S x
    (∀ x,Tendsto (fun j : ℕ => P (2*j+1) x) atTop (𝓝 (A x))) ∧
      (∀ x,Tendsto (fun j : ℕ => P (2*j) x) atTop (𝓝 (B x))) ∧
      ((∃ g : BoolCube n → ℝ,∀ x,Tendsto (fun j => P j x) atTop (𝓝 (g x))) ↔ ∀ S,c S≠ -1) := by
  classical
  intro c P A B
  have bd S : |c S| ≤ 1 := by
    dsimp [c]; rw [boolFourierCoeff_eq_expect]; apply (abs_expect_le univ _).trans
    have e x : |p x*cubeChi n S x|=p x := by
      rcases cubeChi_eq_one_or_neg_one S x with h|h <;> simp [h,abs_of_nonneg (pos x)]
    simp_rw [e]; exact mass.le
  have cf j S : boolFourierCoeff n (P j) S=c S^(j+1) := by
    induction j with
    | zero => simp [P,c]
    | succ j ih =>
      change boolFourierCoeff n (boolConv (P j) p) S=_
      rw [boolFourierCoeff_boolConv,ih,pow_succ]; rfl
  have repr j x : P j x=∑ S : Finset (Fin n),c S^(j+1)*cubeChi n S x := by
    rw [←sum_boolFourierCoeff_mul_cubeChi (P j) x]; simp_rw [cf]
  have even S : Tendsto (fun j : ℕ => (c S^2)^j) atTop (𝓝 (if |c S|=1 then 1 else 0)) := by
    by_cases h : |c S|=1
    · have e := congrArg (fun v : ℝ => v^2) h; simp only [sq_abs,one_pow] at e; simp [h,e]
    · rw [ite_eq_right h]; apply tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
      have e := (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr (lt_of_le_of_ne (bd S) h); simpa using e
  have ev x : Tendsto (fun j : ℕ => P (2*j+1) x) atTop (𝓝 (A x)) := by
    simp_rw [repr,show ∀ j : ℕ,2*j+1+1=2*(j+1) by omega,pow_mul]; dsimp only [A]
    apply tendsto_finsetSum; intro S _; exact ((even S).comp (tendsto_add_atTop_nat 1)).mul_const _
  have od x : Tendsto (fun j : ℕ => P (2*j) x) atTop (𝓝 (B x)) := by
    simp_rw [repr,pow_succ,pow_mul]; dsimp only [B]; apply tendsto_finsetSum; intro S _
    convert ((even S).mul_const (c S)).mul_const (cubeChi n S x) using 2; split_ifs <;> ring
  refine ⟨ev,od,⟨?_,?_⟩⟩
  · rintro ⟨g,h⟩ S neg
    have seq : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
      tendsto_atTop_mono (fun j => by omega : ∀ j : ℕ,j ≤ 2*j) tendsto_id
    have eq x : A x=B x :=
      (tendsto_nhds_unique (ev x) ((h x).comp ((tendsto_add_atTop_nat 1).comp seq))).trans
        (tendsto_nhds_unique ((h x).comp seq) (od x))
    have v := congrArg (fun u => boolFourierCoeff n u S) (funext eq); dsimp only [A,B] at v
    simp only [boolFourierCoeff_sum_mul_cubeChi,neg] at v; norm_num at v
  · intro no; refine ⟨A,fun x => ?_⟩; simp_rw [repr]; dsimp only [A]
    apply tendsto_finsetSum; intro S _
    by_cases h : |c S|=1
    · have e : c S=1 := (abs_eq_abs.mp (show |c S|=|1| by simpa using h)).resolve_right (no S)
      simp [e]
    · rw [ite_eq_right h,zero_mul];
      have v := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (lt_of_le_of_ne (bd S) h)
      simpa only [Function.comp_apply,zero_mul] using
        (v.comp (tendsto_add_atTop_nat 1)).mul_const (cubeChi n S x)

end BooleanCube
