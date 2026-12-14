/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# A unique pooled menu calibration with a fixed outside option

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines samplers on a finite uniform seed space. Existence
and uniqueness for pooled menu frequencies and a common outside option are local.
-/

@[expose] public section

namespace MathlibExt.Probability.PooledMenuOutsideFit
open Finset Real Set Filter

private noncomputable def den {I : Type*} (S : Finset I) (x : I → ℝ) := 1+∑ i∈S,exp (x i)

/-- **Pooled menu counts have a unique common set of positive choice weights.**
Each menu has observed positive mass on every listed item and on a further outside
option common to all menus. Every item occurs somewhere. Retain the menu totals and
pooled counts of each item, not the table of menu-specific counts. There is exactly one
positive vector of item weights, with outside weight one, whose choices proportional to
weight within the offered menu reproduce these pooled counts. The original conditional
preferences need not be proportional or even consistent between two overlapping menus.
Menus can be disjoint on the ordinary items. No constraint is imposed on a supplied
count at a cell outside its menu, since such cells do not enter either total.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan models sampling using finite seeds. Existence and
uniqueness for pooled menu frequencies with a common outside option are derived here. -/
theorem fit {I J : Type*} [Finite I] [Fintype J] [DecidableEq I] (S : J → Finset I)
    (w : J → I → ℝ) (a : J → ℝ) (active : ∀ j i, i ∈ S j → 0 < w j i)
    (outside : ∀ j, 0 < a j) (cover : ∀ i, ∃ j, i ∈ S j) :
    let M := fun j ↦ a j+∑ i∈S j,w j i
    let target := fun i ↦ ∑ j,if i∈S j then w j i else 0
    ∃! r : I → ℝ,(∀ i,0<r i) ∧ ∀ i,
      (∑ j,if i∈S j then M j*r i/(1+∑ k∈S j,r k) else 0)=target i := by
  classical
  let _ := Fintype.ofFinite I
  intro M target
  have dp (j) (x : I → ℝ) : 0<den (S j) x := by
    have h := sum_nonneg (s:=S j) (fun i _ ↦ (exp_pos (x i)).le); dsimp [den]; linarith
  have single (j i) (mem : i∈S j) (x : I → ℝ) : x i≤log (den (S j) x) := by
    apply (le_log_iff_exp_le (dp j x)).2
    have h := single_le_sum (s:=S j) (fun k _ ↦ (exp_pos (x k)).le) mem; dsimp [den]; linarith
  have lg (j) (x : I → ℝ) : 0≤log (den (S j) x) := by
    apply log_nonneg
    dsimp [den]
    exact le_add_of_nonneg_right (sum_nonneg (fun i _ ↦ (exp_pos (x i)).le))
  let row := fun j (x : I → ℝ) ↦ a j*log (den (S j) x)+∑ i∈S j,w j i*(log (den (S j) x)-x i)
  let L := fun x ↦ ∑ j,row j x
  have term (j i) (mem : i∈S j) x : 0≤w j i*(log (den (S j) x)-x i) :=
    mul_nonneg (active _ _ mem).le (sub_nonneg.mpr (single _ _ mem x))
  have rowpos (j) (x : I → ℝ) : 0≤row j x := add_nonneg (mul_nonneg (outside j).le (lg j x))
      (sum_nonneg (fun i hi ↦ term j i hi x))
  have mp (j) : 0<M j := add_pos_of_pos_of_nonneg (outside j) (sum_nonneg (fun i hi ↦ (active _
      _ hi).le))
  choose pick chosen using cover
  let lo := fun i ↦ -(L 0)/w (pick i) i
  let hi := fun i ↦ L 0/a (pick i)
  have bounded (x : I → ℝ) (hx : L x≤L 0) : x∈Set.Icc lo hi := by
    have both (i) : lo i≤x i ∧ x i≤hi i := by
      let j := pick i; have mem : i∈S j := chosen i
      have hrow : row j x≤L 0 := (single_le_sum (s:=univ) (fun k _ ↦ rowpos k x) (mem_univ
          j)).trans hx
      have cell := single_le_sum (s:=S j) (fun k hk ↦ term j k hk x) mem
      have pos0 := mul_nonneg (outside j).le (lg j x)
      have empty := sum_nonneg (s:=S j) (fun i h ↦ term j i h x)
      dsimp only [row] at hrow
      constructor
      · apply (div_le_iff₀ (active j i mem)).2
        linarith only [hrow,cell,pos0,mul_nonneg (active j i mem).le (lg j x)]
      · apply (le_div_iff₀ (outside j)).2
        linarith only [hrow,empty,mul_le_mul_of_nonneg_left (single j i mem x) (outside j).le]
    exact ⟨fun i ↦ (both i).1,fun i ↦ (both i).2⟩
  have cd (j) : Continuous (den (S j)) := continuous_const.add
    (continuous_finsetSum _ (fun i _ ↦ continuous_exp.comp (continuous_apply i)))
  have cl : Continuous L := by
    apply continuous_finsetSum; intro j _; have c := (cd j).log (fun x ↦ (dp j x).ne')
    exact (continuous_const.mul c).add (continuous_finsetSum _ (fun i _ ↦ continuous_const.mul
        (c.sub (continuous_apply i))))
  obtain ⟨x,_,best⟩ := isCompact_Icc.exists_isMinOn (show (Icc lo hi).Nonempty from ⟨0,bounded
      0 le_rfl⟩) cl.continuousOn
  have globalBest (y) : L x≤L y := by
    by_cases h : L y≤L 0
    · exact best (bounded _ h)
    · exact (best (bounded 0 le_rfl)).trans (le_of_not_ge h)
  let r := fun i ↦ exp (x i)
  have normRow (j) y : row j y=M j*log (den (S j) y)-∑ i∈S j,w j i*y i := by
    dsimp only [row,M]; simp only [mul_sub,sum_sub_distrib,←sum_mul,add_mul]; ring
  have sol (i) : (∑ j,if i∈S j then M j*r i/(1+∑ k∈S j,r k) else 0)=target i := by
    let path := fun (s : ℝ) k ↦ x k + (if k=i then s else 0)
    have dz (k) : HasDerivAt (fun s ↦ path s k) (if k=i then 1 else 0) 0 := by
      by_cases h : k=i
      · simpa [path,h] using (hasDerivAt_id' (0:ℝ)).const_add (x k)
      · simpa [path,h] using hasDerivAt_const (0:ℝ) (x k)
    have hder (j) : HasDerivAt (fun s ↦ den (S j) (path s)) (if i∈S j then r i else 0) 0 := by
      have e := (HasDerivAt.fun_sum (u:=S j) (fun k _ ↦ (dz k).exp)).const_add 1
      simpa [den,path,r,mul_ite,sum_ite_eq'] using e
    have hrow (j) : HasDerivAt (fun s ↦ row j (path s))
        (if i∈S j then M j*r i/den (S j) x-w j i else 0) 0 := by
      have e := ((hder j).log (dp j (path 0)).ne').const_mul (M j)
      have l := HasDerivAt.fun_sum (u:=S j) (fun k _ ↦ (dz k).const_mul (w j k))
      simp_rw [normRow]; convert e.sub l using 1
      have at0 : path 0=x := by funext k; simp [path]
      rw [at0]; simp only [mul_ite,mul_one,mul_zero,sum_ite_eq']; split_ifs <;> ring
    have hm : IsLocalMin (fun s ↦ L (path s)) 0 := by
      have at0 : path 0=x := by funext k; simp [path]
      apply Filter.Eventually.of_forall; intro s
      change L (path 0) ≤ L (path s); rw [at0]; exact globalBest _
    have zero := hm.hasDerivAt_eq_zero (HasDerivAt.fun_sum (u:=univ) (fun j _ ↦ hrow j))
    dsimp only [target]; apply sub_eq_zero.mp; rw [←sum_sub_distrib]; convert zero using 1
    apply sum_congr rfl; intro j _; split_ifs <;> simp [den,r]
  refine ⟨r,⟨fun i ↦ exp_pos _,sol⟩,?_⟩
  intro v ⟨vp,vsol⟩
  have compare (u v : I → ℝ) (up : ∀ i,0<u i) (vp : ∀ i,0<v i)
      (eq : ∀ i,(∑ j,if i∈S j then M j*u i/(1+∑ k∈S j,u k) else 0)=
        ∑ j,if i∈S j then M j*v i/(1+∑ k∈S j,v k) else 0) : ∀ i,u i≤v i := by
    intro i; by_contra! bad
    obtain ⟨m,_,top⟩ := univ.exists_max_image (fun k ↦ u k/v k) ⟨i,mem_univ _⟩
    have inc : v m<u m := (one_lt_div (vp m)).1 (((one_lt_div (vp i)).2 bad).trans_le (top i
        (mem_univ _)))
    have strict (j) : u m/(1+∑ k∈S j,u k)>v m/(1+∑ k∈S j,v k) := by
      have denU := sum_nonneg (s:=S j) (fun k _ ↦ (up k).le)
      have denV := sum_nonneg (s:=S j) (fun k _ ↦ (vp k).le)
      apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
      have e := sum_le_sum (s:=S j) (fun k _ ↦ (div_le_div_iff₀ (vp k) (vp m)).1 (top k
          (mem_univ _)))
      rw [←sum_mul,←mul_sum] at e; linarith only [inc,e]
    have cell (j) (mem : m∈S j) : M j*v m/(1+∑ k∈S j,v k)<M j*u m/(1+∑ k∈S j,u k) := by
      simpa only [←mul_div_assoc] using mul_lt_mul_of_pos_left (strict j) (mp j)
    have lt := sum_lt_sum (s:=univ)
      (f:=fun j ↦ if m∈S j then M j*v m/(1+∑ k∈S j,v k) else 0)
      (g:=fun j ↦ if m∈S j then M j*u m/(1+∑ k∈S j,u k) else 0)
      (fun j _ ↦ by
        split_ifs with hj
        · exact (cell j hj).le
        · rfl)
      ⟨pick m,mem_univ _,by simp [chosen m,cell (pick m) (chosen m)]⟩
    exact lt.ne (eq m).symm
  funext i
  exact le_antisymm (compare v r vp (fun k ↦ exp_pos _) (fun k ↦ (vsol k).trans (sol k).symm) i)
    (compare r v (fun k ↦ exp_pos _) vp (fun k ↦ (sol k).trans (vsol k).symm) i)

end MathlibExt.Probability.PooledMenuOutsideFit
