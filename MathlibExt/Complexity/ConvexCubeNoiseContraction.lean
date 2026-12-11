/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Set Real
open scoped BigOperators

/-- **Cube noise contracts convex losses, with strict equality only for constant scores.**
For $|r|\le1$, every convex loss satisfies Jensen's inequality in each noise row, and its
uniform average cannot increase. In particular every absolute moment of real order $p\ge1$
contracts. With strictly convex loss and $|r|<1$, equality in one row is equivalent to
the original score being constant.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.33, p. 63, asks for contraction in the finite Lp norms at
correlations in the closed unit interval with either sign. Pointwise Jensen domination for
arbitrary convex losses and the equality test for strictly convex losses at interior rates are
proved here along with the power-moment inequality. -/
theorem convex_cube_noise_contraction {n : ℕ} (r : ℝ) (hr : |r| ≤ 1) (f : BoolCube n → ℝ) :
    let T := boolNoiseOp r (n := n)
    (∀ F : ℝ → ℝ,ConvexOn ℝ Set.univ F → (∀ x,F (T f x) ≤ T (F ∘ f) x) ∧
      (𝔼 x,F (T f x)) ≤ 𝔼 x,F (f x)) ∧
      (∀ p : ℝ,1 ≤ p → (𝔼 x,|T f x|^p) ≤ 𝔼 x,|f x|^p) ∧
      (|r|<1 → ∀ F : ℝ → ℝ,StrictConvexOn ℝ Set.univ F →
        ∀ x,F (T f x)=T (F ∘ f) x ↔ ∀ y z,f y=f z) := by
  classical
  intro T
  let w := fun (x y : BoolCube n) => ∏ i,(1+r*cubeVal (x i)*cubeVal (y i))/2
  have norm x : ∑ y,w x y=1 := by
    have h := congrFun (boolNoiseOp_const (n := n) r 1) x; simpa [boolNoiseOp,w] using h
  have nn x y : 0 ≤ w x y := by
    apply prod_nonneg; intro i _
    have h : |r*cubeVal (x i)*cubeVal (y i)| ≤ 1 := by simpa [abs_mul] using hr
    have e := neg_abs_le (r*cubeVal (x i)*cubeVal (y i)); linarith
  have jensen (F : ℝ → ℝ) (hF : ConvexOn ℝ Set.univ F) x : F (T f x) ≤ T (F ∘ f) x :=
    hF.map_sum_le (fun y _ => nn x y) (norm x) (fun _ _ => Set.mem_univ _)
  have avg (F : ℝ → ℝ) (hF : ConvexOn ℝ Set.univ F) : (𝔼 x,F (T f x)) ≤ 𝔼 x,F (f x) := by
    exact (expect_le_expect (fun x _ => jensen F hF x)).trans_eq (expect_boolNoiseOp r (F ∘ f))
  refine ⟨fun F h => ⟨jensen F h,avg F h⟩,?_,?_⟩
  · intro p hp; apply avg (fun z : ℝ => |z|^p); refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab; simp only [smul_eq_mul]
    have h := abs_add_le (a*x) (b*y); rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at h
    apply (rpow_le_rpow (abs_nonneg _) h (by linarith)).trans
    exact (convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha hb hab
  · intro strict F h x
    have pos y : 0<w x y := by
      apply prod_pos; intro i _
      have l : |r*cubeVal (x i)*cubeVal (y i)|<1 := by simpa [abs_mul] using strict
      have e := neg_abs_le (r*cubeVal (x i)*cubeVal (y i)); linarith
    have eq := h.map_sum_eq_iff_of_pos (fun y _ => pos y) (norm x) (p := f)
      (fun _ _ => Set.mem_univ _)
    exact ⟨fun e y z => eq.mp e (mem_univ y) (mem_univ z),
      fun h => eq.mpr (fun {y} _ {z} _ => h y z)⟩

end BooleanCube
