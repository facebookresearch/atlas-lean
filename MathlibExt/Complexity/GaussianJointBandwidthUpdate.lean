/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset
open scoped BigOperators

/-- **Updating Gaussian centers and their shared variance has an exact likelihood gain.**
Take a nonempty finite sample $x_i$ with probabilities $w_i>0$ summing to one, and a finite
mixture with fixed positive component weights (they need not sum to one) and a common
variance. Write $R_{ij}$ for the old posterior (responsibility) of component $j$ at $x_i$,
$m_j$ for the old centers and $v>0$ for the old variance. Put $W_j=\sum_i w_iR_{ij}$. Each new
center $b_j$ is the mean of the $x_i$ weighted by $w_iR_{ij}$, and the new common variance $s$
is the pooled residual $\sum_{i,j}w_iR_{ij}(x_i-b_j)^2$. Let $D=\sum_jW_j(m_j-b_j)^2$ be the
center movement cost. When $s>0$, twice the gain in mean log likelihood is
$D/v+(r-1-\log r)+2H$, where $r=s/v$ and $H$ is the $w$-average old-to-new posterior relative
entropy. The likelihood does not decrease, and it is unchanged precisely when no center or
variance changes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, gives the standard Gaussian density. The
finite-sample likelihood gain for jointly updating all centers and their common positive
variance at fixed mixing weights, with a posterior divergence remainder, is proved here. -/
theorem gaussian_joint_bandwidth_update {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] (x w : I → ℝ) (p m : J → ℝ) (v : ℝ) (pw : ∀ i, 0 < w i) (pp : ∀ j, 0 < p j)
    (mass : (∑ i, w i) = 1) (pv : 0 < v) :
    let K := fun (c : J → ℝ) (s : ℝ) i j => p j*exp (-((x i-c j)^2)/(2*s)-log s/2)
    let F := fun c s i => ∑ j,K c s i j
    let R := fun c s i j => K c s i j/F c s i
    let L := fun c s => ∑ i,w i*log (F c s i)
    let W := fun j => ∑ i,w i*R m v i j
    let b := fun j => (∑ i,w i*R m v i j*x i)/W j
    let s := ∑ i,∑ j,w i*R m v i j*(x i-b j)^2
    let D := ∑ j,W j*(m j-b j)^2
    let H := ∑ i,w i*(∑ j,R m v i j*log (R m v i j/R b s i j))
    0<s → 2*(L b s-L m v)=D/v+(s/v-1-log (s/v))+2*H ∧
      L m v≤L b s ∧ (L b s=L m v ↔ b=m ∧ s=v) := by
  classical
  intro K F R L W b s D H ps
  have pk c t i j : 0<K c t i j := mul_pos (pp _) (exp_pos _)
  have pf c t i : 0<F c t i := sum_pos (fun j _ => pk c t i j) univ_nonempty
  have pr c t i j : 0<R c t i j := div_pos (pk ..) (pf ..)
  have sumr c t i : (∑ j,R c t i j)=1 := by
    dsimp only [R]; rw [←sum_div]; exact div_self (pf ..).ne'
  have posW j : 0<W j := sum_pos (fun i _ => mul_pos (pw i) (pr ..)) univ_nonempty
  have bary j : (∑ i,w i*R m v i j*x i)=W j*b j := by dsimp only [b]; field_simp [(posW j).ne']
  let old := ∑ i,∑ j,w i*R m v i j*(x i-m j)^2
  have move : old=s+D := by
    have id i j : w i*R m v i j*(x i-m j)^2=w i*R m v i j*(x i-b j)^2+
        w i*R m v i j*(m j-b j)^2+2*(b j-m j)*(w i*R m v i j*x i-w i*R m v i j*b j) := by ring
    have vanish j : (∑ i,2*(b j-m j)*(w i*R m v i j*x i-w i*R m v i j*b j))=0 := by
      simp_rw [←mul_sum,sum_sub_distrib,←sum_mul,bary]; change _*(W j*b j-W j*b j)=0; ring
    dsimp only [old,s,D]; simp_rw [id,sum_add_distrib]
    rw [sum_comm (f := fun i j => w i*R m v i j*(m j-b j)^2),
      sum_comm (f := fun i j => 2*(b j-m j)*_)]
    simp_rw [←sum_mul,vanish,sum_const_zero,add_zero]; rfl
  have logR c t i j : log (R c t i j)=log (p j)-((x i-c j)^2)/(2*t)-log t/2-log (F c t i) := by
    dsimp only [R]; rw [log_div (pk ..).ne' (pf ..).ne']
    dsimp only [K]; rw [log_mul (pp j).ne' (exp_ne_zero _),log_exp]; ring
  have id i j : w i*R m v i j*(2*(log (F b s i)-log (F m v i)))=
      (w i*R m v i j*(x i-m j)^2)/v-(w i*R m v i j*(x i-b j)^2)/s-
      w i*R m v i j*log (s/v)+2*w i*(R m v i j*log (R m v i j/R b s i j)) := by
    rw [log_div ps.ne' pv.ne',log_div (pr ..).ne' (pr ..).ne',logR,logR]; ring
  have each i : 2*(w i*log (F b s i)-w i*log (F m v i))=
      (∑ j,w i*R m v i j*(x i-m j)^2)/v-(∑ j,w i*R m v i j*(x i-b j)^2)/s-
      w i*log (s/v)+2*(w i*(∑ j,R m v i j*log (R m v i j/R b s i j))) := by
    have eq := sum_congr (s₁ := univ) rfl (fun j _ => id i j)
    simp only [sum_add_distrib,sum_sub_distrib,←sum_div,←sum_mul,←mul_sum,sumr,mul_one] at eq
    linarith only [eq]
  have main : 2*(L b s-L m v)=D/v+(s/v-1-log (s/v))+2*H := by
    have eq := sum_congr (s₁ := univ) rfl (fun i _ => each i)
    simp only [sum_add_distrib,sum_sub_distrib,←sum_div,←sum_mul,←mul_sum,mass,one_mul] at eq
    change 2*(L b s-L m v)=old/v-s/s-log (s/v)+2*H at eq
    rw [move,add_div,div_self ps.ne'] at eq; linarith only [eq]
  have kl i : 0≤∑ j,R m v i j*log (R m v i j/R b s i j) := by
    have lower j : R m v i j-R b s i j≤R m v i j*log (R m v i j/R b s i j) := by
      have z := log_le_sub_one_of_pos (div_pos (pr b s i j) (pr m v i j))
      rw [log_div (pr ..).ne' (pr ..).ne'] at z ⊢
      have t := mul_le_mul_of_nonneg_left z (pr m v i j).le
      have cancel : R m v i j*(R b s i j/R m v i j)=R b s i j := by field_simp [(pr ..).ne']
      simp only [mul_sub,cancel,mul_one] at t; linarith only [t]
    have := sum_le_sum (s := univ) (fun j _ => lower j)
    simpa only [sum_sub_distrib,sumr,sub_self] using this
  have Hpos : 0≤H := sum_nonneg fun i _ => mul_nonneg (pw i).le (kl i)
  have Dpos : 0≤D := sum_nonneg fun j _ => mul_nonneg (posW j).le (sq_nonneg _)
  have ratio := div_pos ps pv; have gap := log_le_sub_one_of_pos ratio
  have cost := div_nonneg Dpos pv.le
  refine ⟨main,by linarith only [main,cost,Hpos,gap],⟨?_,?_⟩⟩
  · intro e
    have d0 : D=0 := (div_eq_zero_iff.mp
      (show D/v=0 by linarith only [main,cost,Hpos,gap,e])).resolve_right pv.ne'
    have same j := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (posW j).le (sq_nonneg _))).mp
      d0 j (mem_univ _)
    have stay j : b j=m j := by
      have zero := (mul_eq_zero.mp (same j)).resolve_left (posW j).ne'
      nlinarith only [zero,sq_nonneg (b j-m j)]
    refine ⟨funext stay,?_⟩
    by_contra ne
    have strict := log_lt_sub_one_of_pos ratio
      (fun one => ne ((div_eq_one_iff_eq pv.ne').mp one))
    linarith only [main,cost,Hpos,strict,e]
  · rintro ⟨bm,sv⟩; rw [bm,sv]

end MathlibExt.Probability
