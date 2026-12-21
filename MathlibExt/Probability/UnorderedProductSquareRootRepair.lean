/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Stability after forgetting which source produced each symbol

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.1, Definition 6.2, p. 169. Vadhan uses statistical distance for finite sources. The effect of
losing the order of two independent outputs is studied here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnorderedProductSquareRootRepair
open Finset

/-- **Joint law after erasing the source order of two independent draws.**
Draw one label independently from each of two laws on the same alphabet, then use a
fair independent swap. The two ordered copies of an unequal pair receive equal mass;
a diagonal entry is the probability of two identical outputs of that label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.1, Definition 6.2, p. 169. Vadhan compares finite output distributions in variation
distance. Here the observation forgets the association of each label with its source. -/
noncomputable def panel {I : Type*} (p q : I → ℝ) (i j : I) := (p i*q j+q i*p j)/2

private noncomputable def sign (a : ℝ) : ℝ := if 0≤a then 1 else -1

private theorem witness (a : ℝ) : |sign a|=1 ∧ sign a*a=|a| := by
  unfold sign; split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

private theorem contract {I : Type*} [Fintype I] (u v : I → ℝ) :
    let r := ∑ i,|u i|; let s := ∑ i,|v i|
    let e := ∑ i,∑ j,|(u i*v j+v i*u j)/2|
    min r s ^ 2 ≤ 3*e := by
  intro r s e
  let dot := fun (x y : I → ℝ) ↦ ∑ i,x i*y i
  let U := fun i ↦ sign (u i); let V := fun i ↦ sign (v i)
  have bound (x y : I → ℝ) (hx : ∀ i,|x i|=1) (hy : ∀ i,|y i|=1) :
      |dot x u*dot y v+dot x v*dot y u| ≤ 2*e := by
    let term := fun i j ↦ x i*y j*((u i*v j+v i*u j)/2)
    have val : dot x u*dot y v+dot x v*dot y u=2*(∑ i,∑ j,term i j) := by
      dsimp only [dot,term]; simp_rw [sum_mul,mul_sum]; rw [←sum_add_distrib]
      apply sum_congr rfl; intro i _; rw [←sum_add_distrib]; apply sum_congr rfl
      intro j _; ring
    have norm : |∑ i,∑ j,term i j|≤e := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ by
        dsimp [term]; rw [abs_mul,abs_mul,hx,hy]; simp))
    rw [val,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have aU i : |U i|=1 := (witness _).1; have aV i : |V i|=1 := (witness _).1
  have ru : dot U u=r := sum_congr rfl (fun i _ ↦ (witness _).2)
  have sv : dot V v=s := sum_congr rfl (fun i _ ↦ (witness _).2)
  have nn : 0≤r := sum_nonneg fun i _ ↦ abs_nonneg _
  have ns : 0≤s := sum_nonneg fun i _ ↦ abs_nonneg _
  have du : |dot V u|≤r := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ by rw
      [abs_mul,aV,one_mul])
  have uu := bound U U aU aU; rw [ru,show r*dot U v+dot U v*r=2*(r*dot U v) by ring,
    abs_mul,abs_mul,abs_of_nonneg nn] at uu; norm_num at uu
  have uv := bound U V aU aV; rw [ru,sv] at uv
  have cross : |dot U v*dot V u|≤|dot U v| * r := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left du (abs_nonneg _)
  have low := (abs_le.mp cross).1; have hi := (abs_le.mp uv).2
  have prod : r*s≤3*e := by linarith only [low,hi,uu]
  rcases le_total r s with h|h
  · rw [min_eq_left h]; nlinarith only [prod,mul_le_mul_of_nonneg_left h nn]
  · rw [min_eq_right h]; nlinarith only [prod,mul_le_mul_of_nonneg_left h ns]

/-- **One global ordering repairs both anonymous sources with dimension-free square-root error.**
For two ordered pairs of normalized nonnegative real laws on the same finite alphabet,
let $d$ be the sum of the absolute differences of the fair-swap panel entries. For
$d>0$, one common matching of the two source pairs has total absolute mass error at
most $2d+6\sqrt d$. The square-root order cannot be improved to a linear bound: for
every $0<t<1/2$, on two labels there are interior source pairs whose panel error is
$4t^2$ but whose best matched error is $4t$. All errors here use full absolute sums,
not half sums, and the alternative matching swaps entire sources, not individual labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.1, Definition 6.2, p. 169. Vadhan defines distance between finite distributions. The
dimension-free perturbation bound and the two-label obstruction address a lost ordering of
independent sources. -/
theorem repair :
    (∀ {I : Type} [Fintype I],∀ p q P Q : I → ℝ,
      (∀ f∈[p,q,P,Q],(∀ i,0≤f i) ∧ (∑ i,f i)=1) →
      let D := ∑ i,∑ j,|panel p q i j-panel P Q i j|
      let err := fun (a b : I → ℝ) ↦ ∑ i,|a i-b i|
      0<D → min (err p P+err q Q) (err p Q+err q P)≤2*D+6*Real.sqrt D) ∧
    ∀ t∈Set.Ioo (0:ℝ) (1/2),∃ p q P Q : Bool → ℝ,
      (∀ f∈[p,q,P,Q],(∀ i,0<f i) ∧ (∑ i,f i)=1) ∧
      (∑ i,∑ j,|panel p q i j-panel P Q i j|)=4*t^2 ∧
      (let err := fun (a b : Bool → ℝ) ↦ ∑ i,|a i-b i|
      min (err p P+err q Q) (err p Q+err q P)=4*t) := by
  constructor
  · intro I _ p q P Q law D err pos
    let m := fun i ↦ (p i+q i)/2; let M := fun i ↦ (P i+Q i)/2
    let x := fun i ↦ (p i-q i)/2; let y := fun i ↦ (P i-Q i)/2
    let u := fun i ↦ x i-y i; let v := fun i ↦ x i+y i
    let A := fun i j ↦ panel p q i j-panel P Q i j
    have lp := law p (by simp); have lq := law q (by simp)
    have lP := law P (by simp); have lQ := law Q (by simp)
    have marg (f g : I → ℝ) (lf : (∑ i,f i)=1) (lg : (∑ i,g i)=1) (i : I) :
       (∑ j,panel f g i j)=(f i+g i)/2 := by
      simp only [panel,←sum_div,sum_add_distrib,←mul_sum,lf,lg,mul_one]
    have mean i : (∑ j,A i j)=m i-M i := by
      dsimp only [A]
      rw [sum_sub_distrib,marg p q lp.2 lq.2,marg P Q lP.2 lQ.2]
    have dmean : (∑ i,|m i-M i|)≤D := by
      apply sum_le_sum; intro i _; rw [←mean i]; exact abs_sum_le_sum_abs _ _
    have mm : (∑ i,M i)=1 := by simp [M,←sum_div,sum_add_distrib,lP.2,lQ.2]
    have ms : (∑ i,m i)=1 := by simp [m,←sum_div,sum_add_distrib,lp.2,lq.2]
    have point i j : |(u i*v j+v i*u j)/2|≤|m i-M i| * m j+M i*|m j-M j|+|A i j| := by
      have id : (u i*v j+v i*u j)/2=(m i-M i)*m j+M i*(m j-M j)-A i j := by
        dsimp [u,v,x,y,m,M,A,panel]
        ring
      rw [id]; apply (abs_sub _ _).trans; apply add_le_add_left
      have mi : 0≤M i := by dsimp [M]; linarith only [(lP.1 i),(lQ.1 i)]
      have mj : 0≤m j := by dsimp [m]; linarith only [(lp.1 j),(lq.1 j)]
      simpa only [abs_mul,abs_of_nonneg mi,abs_of_nonneg mj] using abs_add_le ((m i-M i)*m j)
          (M i*(m j-M j))
    have totals := sum_le_sum (s:=univ) (fun i _ ↦ sum_le_sum (s:=univ) (fun j _ ↦ point i j))
    simp only [sum_add_distrib,←mul_sum,ms,mul_one,←sum_mul,mm,one_mul] at totals
    have con := contract u v
    let r := ∑ i,|u i|; let s := ∑ i,|v i|; let e := ∑ i,∑ j,|(u i*v j+v i*u j)/2|
    change min r s ^2≤3*e at con
    change e≤_+_+D at totals
    have lim : min r s≤3*Real.sqrt D := by
      nlinarith only [con,totals,dmean,Real.sq_sqrt pos.le,Real.sqrt_nonneg D,sq_nonneg (min r
          s-3*Real.sqrt D)]
    have each (a b c d : ℝ) : |a-b|+|c-d|≤2*|(a+c)/2-(b+d)/2|+2*|(a-c)/2-(b-d)/2| := by
      let S := (a+c)/2-(b+d)/2; let T := (a-c)/2-(b-d)/2
      calc |a-b|+|c-d|=|S+T|+|S-T| := by dsimp [S,T]; congr 2 <;> ring
           _ ≤ (|S|+|T|)+(|S|+|T|) := add_le_add (abs_add_le ..) (abs_sub ..)
           _ = _ := by ring
    have L := sum_le_sum (s:=univ) (fun i _ ↦ each (p i) (P i) (q i) (Q i))
    have R := sum_le_sum (s:=univ) (fun i _ ↦ each (p i) (Q i) (q i) (P i))
    have sw i : (Q i-P i)/2= -y i := by dsimp [y]; ring
    simp_rw [add_comm (Q _) (P _),sw,sub_neg_eq_add] at R
    simp only [sum_add_distrib,←mul_sum] at L R
    change err p P+err q Q≤2*_+2*r at L
    change err p Q+err q P≤2*_+2*s at R
    rcases le_total r s with h|h
    · rw [min_eq_left h] at lim; exact (min_le_left ..).trans (by linarith only [L,lim,dmean])
    · rw [min_eq_right h] at lim; exact (min_le_right ..).trans (by linarith only [R,lim,dmean])
  · intro t ht; let p : Bool → ℝ := fun b ↦ if b then 1/2+t else 1/2-t
    let q : Bool → ℝ := fun b ↦ if b then 1/2-t else 1/2+t
    let P : Bool → ℝ := fun _ ↦ 1/2
    refine ⟨p,q,P,P,?_,?_,?_⟩
    · intro f hf; simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl <;> constructor
      all_goals first
        | (intro i; cases i <;> simp [p,q,P] <;> linarith only [ht.1,ht.2])
        | (first | (solve | simp [p,q,P]) | (simp [p,q]; ring))
    · simp [panel,p,q,P]; ring_nf; simp [abs_of_nonneg (sq_nonneg t)]; ring
    · dsimp; simp [p,q,P,abs_of_pos ht.1]; ring

end MathlibExt.Probability.UnorderedProductSquareRootRepair
