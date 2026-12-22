/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two-color occupancy measurements on a thinning grid

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing, pp. 66–67; §3.6, Problem 3.6, frequency moments, pp. 75–76. Vadhan
treats hash addresses and frequency histograms. The colored thinning readout and finite-grid
inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BichromaticDirectoryThinningGrid
open Finset

/-- **Expected number of buckets retaining both colors.** Index positive red
and blue loads by their sizes minus one. The table gives their joint bucket counts.
Thinning each key independently with deletion chances $x,y$ makes the two nonemptiness
probabilities multiply. Empty and monochrome buckets contribute zero, regardless of size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing, pp. 66–67; §3.6, Problem 3.6, frequency moments, pp. 75–76. Vadhan
discusses keys at addresses and frequency moments. The two-color occupancy experiment is defined
here. -/
noncomputable def mixed {r b : ℕ} (h : Fin r → Fin b → ℝ) (x y : ℝ) :=
  ∑ i,∑ j,h i j*(1-x^(i.val+1))*(1-y^(j.val+1))

private theorem inject {n : ℕ} (x : Fin n → ℝ) (sep : Function.Injective x) (off : ∀ i, x i ≠ 1)
    (v : Fin n → ℝ) (zero : ∀ t, (∑ i, v i * (1 - (x t) ^ (i.val + 1))) = 0) : v=0 := by
  classical
  let z : Fin (n+1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) 1 x
  have inj : Function.Injective z := by
    intro i j; refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
      simp [z,off,Function.Injective.eq_iff sep,eq_comm]
  let w : Fin (n+1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) (∑ i,v i) (fun i ↦ -v i)
  have all (j : Fin (n+1)) : (∑ i,w i*(z j)^i.val)=0 := by
    rw [Fin.sum_univ_succ]; dsimp [w]; cases j using Fin.cases with
    | zero => simp [z,sum_neg_distrib]
    | succ t => have e := zero t; simp only [mul_sub,mul_one,sum_sub_distrib] at e
                simp [z,neg_mul,sum_neg_distrib]; linarith only [e]
  have eq := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero inj all
  funext i; have h := congrFun eq i.succ; simpa [w] using h

/-- **Independent thinning grids identify every mixed load count.** Use $r$ distinct
red settings and $b$ distinct blue settings, none equal to one, with positive loads bounded
by $r$ and $b$. The rectangular grid of expected mixed-bucket counts identifies precisely
the interior joint histogram. Additional red-only and blue-only occupancy curves determine
both axes, leaving only the empty count, fixed by the total bucket count. No bucket names
can be inferred from these pooled readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing, pp. 66–67; §3.6, Problem 3.6, frequency moments, pp. 75–76. Vadhan
studies dictionary collisions and frequency counts. The two-dimensional thinning inverse and
recovery of the axes are proved here. -/
theorem identify {r b : ℕ} (x : Fin r → ℝ) (y : Fin b → ℝ) (sx : Function.Injective x)
    (sy : Function.Injective y) (hx : ∀ i, x i ≠ 1) (hy : ∀ j, y j ≠ 1)
    (h g : Fin r → Fin b → ℝ) (R S : Fin r → ℝ) (B C : Fin b → ℝ) (e f : ℝ) :
    let red := fun (H : Fin r → Fin b → ℝ) A t ↦ ∑ i,(A i+∑ j,H i j)*(1-t^(i.val+1))
    let blue := fun (H : Fin r → Fin b → ℝ) A t ↦ ∑ j,(A j+∑ i,H i j)*(1-t^(j.val+1))
    let total := fun (H : Fin r → Fin b → ℝ) A D (z : ℝ) ↦ z+(∑ i,A i)+(∑ j,D j)+(∑ i,∑ j,H i j)
    ((∀ i j,mixed h (x i) (y j)=mixed g (x i) (y j)) ↔ h=g) ∧
      ((∀ i j,mixed h (x i) (y j)=mixed g (x i) (y j)) →
        (∀ i,red h R (x i)=red g S (x i)) → (∀ j,blue h B (y j)=blue g C (y j)) →
        total h R B e=total g S C f → R=S ∧ B=C ∧ e=f) := by
  classical
  intro red blue total
  have inv {n : ℕ} (x : Fin n → ℝ) (sep : Function.Injective x) (off : ∀ i,x i≠1) (v w : Fin n → ℝ)
      (eq : ∀ t,(∑ i,v i*(1-(x t)^(i.val+1)))=∑ i,w i*(1-(x t)^(i.val+1))) : v=w := by
    have z := inject x sep off (fun i ↦ v i-w i) (fun t ↦ by
      simp only [sub_mul,sum_sub_distrib]; exact sub_eq_zero.mpr (eq t))
    funext i; exact sub_eq_zero.mp (congrFun z i)
  have iff' : (∀ i j,mixed h (x i) (y j)=mixed g (x i) (y j)) ↔ h=g := by
    constructor; swap; · rintro rfl; simp
    intro eq
    have split (H : Fin r → Fin b → ℝ) i j : mixed H (x i) (y j)=
        ∑ k,(∑ l,H k l*(1-(y j)^(l.val+1)))*(1-(x i)^(k.val+1)) := by
      dsimp only [mixed]; apply sum_congr rfl; intro k _; rw [sum_mul]
      apply sum_congr rfl; intro l _; ring
    have row j := inv x sx hx _ _ (fun i ↦ (split h i j).symm.trans ((eq i j).trans (split g i j)))
    funext k; exact inv y sy hy _ _ (fun j ↦ congrFun (row j) k)
  refine ⟨iff',?_⟩; intro eq a d sum; obtain rfl := iff'.mp eq
  have redEq := inv x sx hx _ _ a; have blueEq := inv y sy hy _ _ d
  have rr : R=S := funext (fun i ↦ add_right_cancel (congrFun redEq i))
  have bb : B=C := funext (fun i ↦ add_right_cancel (congrFun blueEq i))
  subst S; subst C; exact ⟨rfl,rfl,by dsimp [total] at sum; linarith only [sum]⟩

end MathlibExt.Combinatorics.BichromaticDirectoryThinningGrid
