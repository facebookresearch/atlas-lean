/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private theorem sameSide (x y s : ℤ) :
    (if ((x<s ∧ y<s) ∨ (s<x ∧ s<y)) ∧ x≠y then (1:ℤ) else 0) ≤
      min |x-y| |s-y| + min |y-x| |s-x| - |x-y| := by
  split_ifs <;> simp only [abs_eq_max_neg] <;> omega

private theorem dropOne {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (w : I → ℝ)
    (nn : ∀ i, 0 ≤ w i) : ∃ a,(∑ i,if i=a then 0 else w i)^2 ≤
      ∑ i,∑ j,if i=j then 0 else w i * w j := by
  obtain ⟨a,_,best⟩ := exists_max_image univ w univ_nonempty; refine ⟨a,?_⟩
  let S := ∑ i,w i
  have remove i : (if i=a then 0 else w i)=w i-(if i=a then w i else 0) := by split <;> simp_all
  have off i j : (if i=j then 0 else w i*w j)=w i*w j-(if i=j then w i*w j else 0) := by
    split <;> simp_all
  have cap : (∑ i,w i*w i)≤S*w a := by
    dsimp [S]; rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (best i hi) (nn i)
  have ma : w a≤S := single_le_sum (fun i _ => nn i) (mem_univ a)
  simp_rw [remove,off,sum_sub_distrib]; simp only [sum_ite_eq',sum_ite_eq,mem_univ,ite_true]
  simp_rw [←mul_sum]; rw [←sum_mul]; change (S-w a)^2≤S*S-∑ i,w i*w i
  nlinarith only [cap,mul_nonneg (nn a) (sub_nonneg.mpr ma)]

/-- **Nearly halving independent seek distance with a fixed spare concentrates demand.**
Let the addresses $x_i$ be distinct integers indexed by a finite type, let $p_i\ge0$ be
weights, and let $k$ be a spare site. Put
$E=\sum_{i,j}p_ip_j\min(|x_i-x_j|,|x_k-x_j|)-\frac12\sum_{i,j}p_ip_j|x_i-x_j|$. There are
at most two other addresses $a,b$ such that the square of the weight outside $\{k,a,b\}$ is
at most $4E$. The square-root order cannot be improved in general: put weights
$t,t,1-3t,t$ on four consecutive sites, with $0<t<1/4$. The minimum of $E$ over spare choices
is $t^2$, although every set of three sites omits at least weight $t$.

Read probabilistically, with weights of total mass one, successive requests are independent
draws from $p$, and to reach the next address one starts either at the preceding address or
at the spare, whichever is closer. Then $E$ is the expected distance under this rule minus
half the ordinary expected distance between two requests. The theorem proves the statement
about $E$ above, not this model.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the independent finite requests. The
three-site stability bound and its square-root obstruction are proved here. -/
theorem one_spare_three_site_concentration :
    let excess := fun {I : Type} [Fintype I] (x : I → ℤ) (p : I → ℝ) (k : I) =>
      let d := fun i j => |x i-x j|
      (∑ i,∑ j,p i*p j*(min (d i j) (d k j):ℤ))-(∑ i,∑ j,p i*p j*(d i j:ℤ))/2
    (∀ {I : Type} [Fintype I] [DecidableEq I] (x : I → ℤ) (p : I → ℝ) (k : I),
      Function.Injective x → (∀ i,0≤p i) → ∃ a b : I,
        (∑ i,if i=k ∨ i=a ∨ i=b then 0 else p i)^2≤4*excess x p k) ∧
      ∀ t∈Set.Ioo (0:ℝ) (1/4),let p : Fin 4 → ℝ := ![t,t,1-3*t,t]
        IsLeast (Set.range (excess (fun i : Fin 4 => (i.val:ℤ)) p)) (t^2) ∧
          ∀ a b c : Fin 4,t≤∑ i,if i=a ∨ i=b ∨ i=c then 0 else p i := by
  classical
  intro excess; constructor
  · intro I _ _ x p k inj pn; let _ : Nonempty I := ⟨k⟩
    let L := fun i => if x i<x k then p i else 0
    let R := fun i => if x k<x i then p i else 0
    have lp i : 0≤L i := by dsimp only [L]; split <;> simp_all only [le_refl]
    have rp i : 0≤R i := by dsimp only [R]; split <;> simp_all only [le_refl]
    obtain ⟨a,la⟩ := dropOne L lp; obtain ⟨b,rb⟩ := dropOne R rp; refine ⟨a,b,?_⟩
    let u := ∑ i,if i=a then 0 else L i; let v := ∑ i,if i=b then 0 else R i
    let out := ∑ i,if i=k ∨ i=a ∨ i=b then 0 else p i
    have outside : out≤u+v := by
      dsimp only [out,u,v]; rw [←sum_add_distrib]; apply sum_le_sum; intro i _
      by_cases h : i=k ∨ i=a ∨ i=b
      · rw [ite_eq_left h]; split_ifs <;> linarith only [lp i,rp i]
      · obtain ⟨ik,ia,ib⟩ : i≠k ∧ i≠a ∧ i≠b := by tauto
        simp only [ite_eq_right h,ite_eq_right ia,ite_eq_right ib,L,R]
        rcases lt_or_gt_of_ne (inj.ne ik) with l|g
        · simp [l,not_lt_of_gt l]
        · simp [g,not_lt_of_gt g]
    let d := fun i j => |x i-x j|
    let cost := fun i j => min (d i j) (d k j)
    let slack := fun i j => cost i j+cost j i-d i j
    have cell i j : (if i=j then 0 else L i*L j)+(if i=j then 0 else R i*R j)≤
        p i*p j*(slack i j:ℤ) := by
      have price := sameSide (x i) (x j) (x k)
      change _≤slack i j at price
      have realPrice : ((if ((x i<x k ∧ x j<x k) ∨ (x k<x i ∧ x k<x j)) ∧ x i≠x j then (1:ℤ)
          else 0):ℝ)≤(slack i j:ℝ) := by exact_mod_cast price
      apply le_trans _ (mul_le_mul_of_nonneg_left realPrice (mul_nonneg (pn i) (pn j)))
      dsimp only [L,R]; split_ifs <;> grind [Function.Injective]
    have all := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => cell i j))
    simp_rw [sum_add_distrib] at all
    let C := ∑ i,∑ j,p i*p j*(cost i j:ℤ)
    let D := ∑ i,∑ j,p i*p j*(d i j:ℤ)
    have norm : (∑ i,∑ j,p i*p j*(slack i j:ℤ))=2*C-D := by
      have swap : (∑ i,∑ j,p i*p j*(cost j i:ℤ))=C := by
        rw [sum_comm]; dsimp [C]; apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro j _; ring
      dsimp only [slack]; push_cast; simp_rw [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
      change C+(∑ i,∑ j,p i*p j*(cost j i:ℤ))-D=2*C-D; rw [swap]; ring
    rw [norm] at all
    have nn : 0≤out := sum_nonneg fun i _ => by split <;> simp_all only [le_refl]
    have sq := sq_le_sq₀ nn (nn.trans outside) |>.mpr outside
    change u^2≤_ at la; change v^2≤_ at rb; change out^2≤4*(C-D/2)
    nlinarith only [sq,la,rb,all,sq_nonneg (u-v)]
  · intro t box p; let x := fun i : Fin 4 => (i.val:ℤ)
    have lo : t≤1-3*t := by linarith only [box.2]
    have pos := box.1
    have form (i : Fin 4) : excess x p i=(![2*t-5*t^2,(1-3*t)*t,t^2,2*t-5*t^2] : Fin 4 → ℝ) i := by
      fin_cases i <;> norm_num [x,p,excess,Fin.sum_univ_four] <;> ring
    constructor
    · refine ⟨⟨2,form 2⟩,?_⟩; rintro _ ⟨i,rfl⟩; rw [form]; fin_cases i <;> dsimp <;>
        nlinarith only [mul_nonneg pos.le (sub_nonneg.mpr lo),sq_nonneg t]
    · intro a b c; obtain ⟨i,ia,ib,ic⟩ : ∃ i : Fin 4,i≠a ∧ i≠b ∧ i≠c := by
        revert a b c; decide
      have le (j : Fin 4) : t≤p j := by fin_cases j <;> simp [p,lo]
      have nn j (_ : j∈univ) : 0≤(if j=a ∨ j=b ∨ j=c then 0 else p j) := by
        split <;> first | exact le_rfl | exact pos.le.trans (le j)
      have z := single_le_sum nn (mem_univ i); simpa [ia,ib,ic] using (le i).trans (by
        simpa [ia,ib,ic] using z)

end MathlibExt.Probability
