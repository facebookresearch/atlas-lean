/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset MeasureTheory
open scoped BigOperators Interval

private theorem arcSquare (a b c : ℝ) :
    (∫ t : ℝ in (0:ℝ)..1,((1-t)*a+t*b-c)^2)=
      (a^2+a*b+b^2)/3-c*(a+b)+c^2 := by
  let F := fun t : ℝ => (a-c)^2*t+(a-c)*(b-a)*t^2+(b-a)^2/3*t^3
  have d t : HasDerivAt F (((1-t)*a+t*b-c)^2) t := by
    have id := hasDerivAt_id t
    have h := (((id.const_mul ((a-c)^2)).add ((id.pow 2).const_mul ((a-c)*(b-a)))).add
      ((id.pow 3).const_mul ((b-a)^2/3)))
    convert h using 1 <;> first | rfl | (simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]; dsimp only [F]; ring

/-- **Best boundary origin and mean origin cost of a randomized circular PIT.**
Put $n>0$ histogram bins in cyclic order, with positive reference masses $q$ and
nonnegative actual masses $p$, both normalized. Within each bin spread its observed
mass uniformly over the reference arc. The cumulative mass excess $d_j$ at boundary
$j$ interpolates linearly across each arc. Starting at a cut with excess $c$ subtracts
$c$ from that discrepancy. For integrated squared error the best bin boundaries are
exactly the ones closest to the mean arc excess $m$. The cost at a uniform random
interior origin averages to twice the variance of the excess on the circle.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23, pp. 37–38, asks about distances between two cube
densities. The exact origin dependence of a circular histogram calibration discrepancy is proved
here. -/
theorem circular_pit_origin_cost (n : ℕ) (p q : ℕ → ℝ) (pm : (∑ i ∈ range n, p i) = 1)
    (qm : (∑ i ∈ range n, q i) = 1) :
    let d := fun j => ∑ i∈range j,(p i-q i)
    let x := fun i (t : ℝ) => (1-t)*d i+t*d (i+1)
    let m := ∑ i∈range n,q i*((d i+d (i+1))/2)
    let J := fun c : ℝ => ∑ i∈range n,q i*(∫ t : ℝ in (0:ℝ)..1,(x i t-c)^2)
    let rot := fun k s => ∑ j∈range s,(p ((k+j)%n)-q ((k+j)%n))
    (∀ k<n,(∑ s∈range n,q ((k+s)%n)*(∫ t : ℝ in (0:ℝ)..1,
      (rot k s+t*(p ((k+s)%n)-q ((k+s)%n)))^2))=J (d k)) ∧ d n=0 ∧ (∀ c,J c=J m+(c-m)^2) ∧
      (∑ i∈range n,q i*(∫ t : ℝ in (0:ℝ)..1,J (x i t)))=2*J m ∧
        ∀ j<n,((∀ k<n,J (d j)≤J (d k)) ↔ ∀ k<n,|d j-m|≤|d k-m|) := by
  intro d x m J rot
  let B := ∑ i∈range n,q i*((d i^2+d i*d (i+1)+d (i+1)^2)/3)
  have poly c : J c=B-2*c*m+c^2 := by
    dsimp only [J,x,B,m]; simp_rw [arcSquare]
    have term i : q i*((d i^2+d i*d (i+1)+d (i+1)^2)/3-c*(d i+d (i+1))+c^2)=
        q i*((d i^2+d i*d (i+1)+d (i+1)^2)/3)-(2*c)*(q i*((d i+d (i+1))/2))+q i*c^2 := by ring
    simp_rw [term,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,qm,one_mul]
  have gap c : J c=J m+(c-m)^2 := by rw [poly c,poly m]; ring
  have closed : d n=0 := by dsimp only [d]; rw [sum_sub_distrib,pm,qm,sub_self]
  have step i : d (i+1)=d i+(p i-q i) := by dsimp only [d]; rw [sum_range_succ]
  refine ⟨?_,closed,gap,?_,?_⟩
  · intro k hk; have pos : 0<n := by omega
    have prefixRot s : rot k s=d ((k+s)%n)-d k := by
      induction s with
      | zero => simp [rot,Nat.mod_eq_of_lt hk]
      | succ s ih =>
        change (∑ j∈range (s+1),(p ((k+j)%n)-q ((k+j)%n)))=_
        rw [sum_range_succ]; change rot k s+_= _; rw [ih]
        let j := (k+s)%n; have lt : j<n := Nat.mod_lt _ pos
        have idx : (k+(s+1))%n=(j+1)%n := by dsimp only [j]; rw [Nat.mod_add_mod,Nat.add_assoc]
        rw [idx]; by_cases e : j+1=n
        · rw [e,Nat.mod_self]; have h := step j; rw [e,closed] at h
          have d0 : d 0=0 := by simp [d]
          rw [d0]; change d j-d k+(p j-q j)=0-d k; linarith only [h]
        · rw [Nat.mod_eq_of_lt (by omega : j+1<n),step]; ring
    let f := fun i => q i*(∫ t : ℝ in (0:ℝ)..1,(x i t-d k)^2)
    have cyclic : (∑ s∈range n,f ((k+s)%n))=∑ i∈range n,f i := by
      have sz : n-k+k=n := Nat.sub_add_cancel hk.le
      have split := sum_range_add (fun s => f ((k+s)%n)) (n-k) k
      rw [sz] at split; rw [split]
      have a s (hs : s∈range (n-k)) : (k+s)%n=k+s :=
        Nat.mod_eq_of_lt (by have := mem_range.mp hs; omega)
      have b s (hs : s∈range k) : (k+(n-k+s))%n=s := by
        rw [show k+(n-k+s)=s+n by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt ((mem_range.mp hs).trans hk)]
      rw [sum_congr rfl (fun s hs => congrArg f (a s hs)),
        sum_congr rfl (fun s hs => congrArg f (b s hs)),add_comm]
      simpa only [Nat.add_sub_of_le hk.le] using (sum_range_add f k (n-k)).symm
    rw [←show (∑ i∈range n,f i)=J (d k) from rfl,←cyclic]; apply sum_congr rfl; intro s _
    dsimp only [f]; congr 1; apply intervalIntegral.integral_congr; intro t _
    rw [prefixRot]; dsimp only [x]; rw [step]; ring
  · have h i : (∫ t : ℝ in (0:ℝ)..1,J (x i t))=J m+∫ t : ℝ in (0:ℝ)..1,(x i t-m)^2 := by
      conv_lhs => arg 1; intro t; rw [gap (x i t)]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by dsimp only [x]; fun_prop) _ _),
        intervalIntegral.integral_const]; simp
    simp_rw [h,mul_add,sum_add_distrib,←sum_mul,qm,one_mul]; change J m+J m=2*J m; ring
  · intro j _; apply forall_congr'; intro k; apply imp_congr_right; intro _
    rw [gap (d j),gap (d k),add_le_add_iff_left,sq_le_sq]

end MathlibExt.Probability
