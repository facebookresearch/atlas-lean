/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Comparison panels with balanced replication

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance of sums, pp. 68–69; §2.3.1, sampling finite scores, p. 24. Vadhan analyzes means
and expands second moments. The comparison covariance model and the optimal joint design are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BalancedComparisonPanelRisk
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- **Row replication count.** A binary comparison panel uses each selected cell
once. Its row count is the number of selected comparisons sharing that row observation.
Column replication is the same quantity for the transpose panel.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance of sums, pp. 68–69; §2.3.1, sampling finite scores, p. 24. Vadhan expands the
variance of sample sums. Here the selection is a prescribed bipartite comparison panel. -/
def deg (x : I → J → Bool) (i : I) : ℤ := ∑ j,((x i j).toNat:ℤ)

/-- **Squared replication total.** Sum squared integer degrees on one margin of a
finite panel. The row and column totals count ordered pairs of comparisons sharing an index.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance of sums, pp. 68–69; §2.3.1, sampling finite scores, p. 24. Vadhan expands sample
second moments into pair terms. These degree-square counts describe a chosen panel. -/
def energy {K : Type*} [Fintype K] (v : K → ℤ) := ∑ i,(v i)^2
private def spread {K : Type*} (v : K → ℤ) := ∀ i j,v i≤v j+1

private theorem improve (x : I → J → Bool) :
    ∃ y : I → J → Bool,(∀ j,deg (Function.swap y) j=deg (Function.swap x) j) ∧ spread (deg y) := by
  classical
  let F := univ.filter (fun y : I → J → Bool ↦ ∀ j,deg (Function.swap y) j=deg (Function.swap x) j)
  obtain ⟨y,hy,best⟩ := exists_min_image F (fun y ↦ energy (deg y)) ⟨x,by simp [F]⟩
  refine ⟨y,(mem_filter.mp hy).2,?_⟩; intro a b; by_contra! h
  have ne : a ≠ b := by rintro rfl; omega
  obtain ⟨c,ac,bc⟩ : ∃ j,y a j=true ∧ y b j=false := by
    by_contra! none; have pt j : ((y a j).toNat:ℤ)≤(y b j).toNat := by
      cases ea : y a j <;> cases eb : y b j <;> simp_all
    exact (not_le_of_gt (show deg y b<deg y a by omega)) (sum_le_sum (fun j _ ↦ pt j))
  let z := fun i j ↦ if j=c then y (Equiv.swap a b i) j else y i j
  have cols j : deg (Function.swap z) j=deg (Function.swap y) j := by
    by_cases j0 : j=c
    · subst j; dsimp [deg,Function.swap,z]; simp only [ite_true]
      exact Equiv.sum_comp (Equiv.swap a b) (fun i ↦ ((y i c).toNat:ℤ))
    · simp [deg,Function.swap,z,j0]
  have row i : deg z i=deg y i+((y (Equiv.swap a b i) c).toNat:ℤ)-(y i c).toNat := by
    have cell j : ((z i j).toNat:ℤ)=((y i j).toNat:ℤ)+
        (if j=c then ((y (Equiv.swap a b i) c).toNat:ℤ)-(y i c).toNat else 0) := by
      by_cases eq : j=c <;> simp [z,eq]
    dsimp only [deg]; simp_rw [cell,sum_add_distrib]; simp; ring
  have changeE i : (deg z i)^2=(deg y i)^2+(if i=a then -2*deg y a+1 else 0)+
      (if i=b then 2*deg y b+1 else 0) := by
    rw [row]; by_cases ia : i=a
    · subst i; simp [ne,ac,bc]; ring
    · by_cases ib : i=b
      · subst i; simp [ne.symm,ac,bc]; ring
      · simp [ia,ib,Equiv.swap_apply_of_ne_of_ne ia ib]
  have bd := best z (mem_filter.mpr ⟨mem_univ _,fun j ↦ (cols j).trans ((mem_filter.mp hy).2 j)⟩)
  dsimp [energy] at bd; simp_rw [changeE,sum_add_distrib] at bd; simp at bd; omega

private theorem squareMin {K : Type*} [Fintype K] [Nonempty K] (x y : K → ℤ)
    (sx : spread x) (same : ∑ i, x i = ∑ i, y i) :
    energy x ≤ energy y ∧ (energy x=energy y ↔ spread y) := by
  classical
  have lower (u v : K → ℤ) (s : spread u) (sm : ∑ i,u i=∑ i,v i) :
      energy u≤energy v ∧ (energy u=energy v → spread v) := by
    obtain ⟨i,_,low⟩ := exists_min_image univ u univ_nonempty; let q := u i
    have pair j : u j=q ∨ u j=q+1 := by
      have a := low j (mem_univ _); have b := s j i; dsimp [q]; omega
    have nn j : 0≤(v j-q)*(v j-q-1) := by
      by_cases h : v j≤q
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have poly (z : ℤ) : (z-q)*(z-q-1)=z^2-(2*q+1)*z+q*(q+1) := by ring
    have flat j : (u j-q)*(u j-q-1)=0 := by rcases pair j with h|h <;> rw [h] <;> ring
    have total (z : K → ℤ) :
        (∑ j,(z j-q)*(z j-q-1))=energy z-(2*q+1)*(∑ j,z j)+∑ _ : K,q*(q+1) := by
      simp_rw [poly,sum_add_distrib,sum_sub_distrib,← mul_sum]; rfl
    have zu := total u; simp_rw [flat,sum_const_zero] at zu; rw [sm] at zu
    have nv := sum_nonneg (s := univ) (fun j _ ↦ nn j); have zv := total v
    refine ⟨by omega,?_⟩; intro equal
    have zero : (∑ j,(v j-q)*(v j-q-1))=0 := by omega
    have either j := mul_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun j _ ↦ nn j)).mp zero j (mem_univ _))
    intro j k; rcases either j with h|h <;> rcases either k with g|g <;> omega
  obtain ⟨le,eq⟩ := lower x y sx same
  exact ⟨le,⟨eq,fun sy ↦ le_antisymm le (lower y x sy same.symm).1⟩⟩

private theorem sumEq {K L : Type*} [Fintype K] [Fintype L] (z : K → L → Bool) :
    (∑ i,deg z i)=∑ j,deg (Function.swap z) j := sum_comm

/-- **Covariance sum of a comparison panel.** Assign covariance contributions $a$
to a shared row, $b$ to a shared column, and $c$ to a repeated cell. The sum over all
ordered pairs of selected comparisons equals the two weighted margin energies plus $c$
per selection. When these are the covariances of the readouts, this is the variance of
their sum before normalization by the square of the panel size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance of sums, pp. 68–69; §2.3.1, sampling finite scores, p. 24. Vadhan expands the
variance of a finite sum. The two-index panel covariance formula is proved here. -/
theorem covariance [DecidableEq I] [DecidableEq J] (x : I → J → Bool) (a b c : ℝ) :
    let v := fun i j ↦ ((x i j).toNat:ℝ)
    let cov := fun i j k l ↦ (if k=i then a else 0)+(if l=j then b else 0)+
      (if k=i ∧ l=j then c else 0)
    (∑ i,∑ j,v i j*(∑ k,∑ l,v k l*cov i j k l)) =
      a*(energy (deg x):ℝ)+b*(energy (deg (Function.swap x)):ℝ)+c*(∑ i,deg x i) := by
  classical
  intro v cov
  have row i : (∑ j,v i j)=(deg x i:ℝ) := by simp [v,deg]
  have col j : (∑ i,v i j)=(deg (Function.swap x) j:ℝ) := by simp [v,deg,Function.swap]
  have inner i j : (∑ k,∑ l,v k l*cov i j k l)=
      (deg x i:ℝ)*a+(deg (Function.swap x) j:ℝ)*b+v i j*c := by
    have part k : (∑ l,v k l*cov i j k l)=(if k=i then (deg x k:ℝ)*a else 0)+
        v k j*b+(if k=i then v k j*c else 0) := by
      by_cases eq : k=i <;> simp [cov,eq,mul_add,sum_add_distrib,mul_ite,← sum_mul,row]
    simp_rw [part,sum_add_distrib]; simp [← sum_mul,col]
  have pt i j : v i j*(v i j*c)=c*v i j := by dsimp [v]; cases x i j <;> simp
  simp_rw [inner,mul_add,sum_add_distrib,pt]
  have one : (∑ i,∑ j,v i j*((deg x i:ℝ)*a))=a*(energy (deg x):ℝ) := by
    simp_rw [← sum_mul,row]; dsimp [energy]; push_cast; rw [mul_sum]
    apply sum_congr rfl; intro i _; ring
  have two : (∑ i,∑ j,v i j*((deg (Function.swap x) j:ℝ)*b))=
      b*(energy (deg (Function.swap x)):ℝ) := by
    rw [sum_comm]; simp_rw [← sum_mul,col]; dsimp [energy]; push_cast; rw [mul_sum]
    apply sum_congr rfl; intro j _; ring
  rw [one,two]; simp_rw [← mul_sum,row]; norm_cast

/-- **Minimum-variance simple comparison panels at a fixed comparison count.**
Take finite nonempty row and column index sets. Suppose the variance of the sum of the
selected readouts is modeled by $a$ times squared row replications, $b$ times squared
column replications and $c$ per selected cell. This is the covariance-sum model with a
shared-row term $a$, shared-column term $b$ and cell-specific term $c$. For any feasible
comparison count there exists a simple panel with both degree spreads at most one.
It minimizes the variance for all nonnegative $a,b$. Equality requires balancing each
side with strictly positive coefficient; a zero coefficient imposes no such condition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance of sums, pp. 68–69; §2.3.1, sampling finite scores, p. 24. Vadhan expands second
moments of sample averages. The comparison-panel covariance model and optimal fixed-size design
are proved here. -/
theorem optimum [Nonempty I] [Nonempty J] (G : I → J → Bool) (a b c : ℝ) (pa : 0 ≤ a) (pb : 0 ≤ b) :
    let N := fun (x : I → J → Bool) ↦ ∑ i,deg x i
    let risk := fun (x : I → J → Bool) ↦
      a*(energy (deg x):ℝ)+b*(energy (deg (Function.swap x)):ℝ)+c*N x
    ∃ x,N x=N G ∧ (∀ i j,deg x i≤deg x j+1) ∧
      (∀ i j,deg (Function.swap x) i≤deg (Function.swap x) j+1) ∧
      ∀ y,N y=N G → risk x≤risk y ∧ (risk x=risk y ↔
        (0<a → ∀ i j,deg y i≤deg y j+1) ∧
          (0<b → ∀ i j,deg (Function.swap y) i≤deg (Function.swap y) j+1)) := by
  classical
  intro N risk
  obtain ⟨z,cols,rz⟩ := improve G; obtain ⟨v,left,cv⟩ := improve (Function.swap z)
  let x := Function.swap v
  have rx : spread (deg x) := by intro i j; dsimp [x]; rw [left,left]; exact rz ..
  have nx : N x=N G := by
    dsimp [N,x]; simp_rw [left]; change (∑ i,deg z i)=∑ i,deg G i
    rw [sumEq z,sumEq G]; simp_rw [cols]
  refine ⟨x,nx,rx,cv,?_⟩; intro y ny; have rowN : ∑ i,deg x i=∑ i,deg y i := nx.trans ny.symm
  have colN : (∑ j,deg (Function.swap x) j)=∑ j,deg (Function.swap y) j :=
    (sumEq x).symm.trans (rowN.trans (sumEq y))
  obtain ⟨lr,er⟩ := squareMin _ _ rx rowN
  obtain ⟨lc,ec⟩ := squareMin _ _ (show spread (deg (Function.swap x)) from cv) colN
  let r : ℝ := energy (deg y)- (energy (deg x):ℝ)
  let s : ℝ := energy (deg (Function.swap y))-(energy (deg (Function.swap x)):ℝ)
  have pr : 0≤r := sub_nonneg.mpr (by exact_mod_cast lr)
  have ps : 0≤s := sub_nonneg.mpr (by exact_mod_cast lc)
  have diff : risk y-risk x=a*r+b*s := by dsimp [risk,r,s]; rw [nx,ny]; ring
  have gr : 0≤a*r := mul_nonneg pa pr; have gs : 0≤b*s := mul_nonneg pb ps
  refine ⟨by linarith,⟨?_,?_⟩⟩
  · intro e; constructor
    · intro h; apply er.mp
      have z : r=0 := (mul_eq_zero.mp (by linarith : a*r=0)).resolve_left h.ne'
      exact_mod_cast (sub_eq_zero.mp z).symm
    · intro h; apply ec.mp
      have z : s=0 := (mul_eq_zero.mp (by linarith : b*s=0)).resolve_left h.ne'
      exact_mod_cast (sub_eq_zero.mp z).symm
  · rintro ⟨hs,ht⟩; have z : a*r=0 := by
      by_cases h : a=0; · rw [h,zero_mul]
      dsimp [r]; rw [er.mpr (hs (lt_of_le_of_ne pa (Ne.symm h))),sub_self,mul_zero]
    have zz : b*s=0 := by
      by_cases h : b=0; · rw [h,zero_mul]
      dsimp [s]; rw [ec.mpr (ht (lt_of_le_of_ne pb (Ne.symm h))),sub_self,mul_zero]
    linarith

end MathlibExt.Probability.BalancedComparisonPanelRisk
