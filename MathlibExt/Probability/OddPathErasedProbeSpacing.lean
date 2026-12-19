/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Worst one-probe loss on a path with protected ends

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Computational Problem 2.23, p. 24. Vadhan formulates estimation of an oracle average by
sampling. The interval placement problem here uses the squared-gap cost after one deletion.
-/

@[expose] public section
namespace MathlibExt.Probability.OddPathErasedProbeSpacing
open Finset

/-- **Sum of squared gaps after erasing an interior probe on a path.**
In order from the left end, the gaps are $x_0,y_0,x_1,\ldots,y_{m-1},x_m$.
An erasure joins $y_i$ to $x_i$ or $x_{i+1}$; its squared gap replaces their two
squares. Both endpoints are protected. Only indices $i<m$ are erasure scenarios.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Computational Problem 2.23, p. 24. Vadhan formulates a sampling problem for an oracle
average. Here the placement penalty after losing a sample is the sum of squared surviving gap
lengths. -/
noncomputable def loss (m : ℕ) (x y : ℕ → ℝ) (i : ℕ) (right : Bool) :=
  (∑ j∈range (m+1),(x j)^2) + (∑ j∈range m,(y j)^2) +
    2 * (if right then x (i+1) else x i) * y i

private theorem coverage (m : ℕ) (U V : ℕ → ℝ) :
    (∑ i∈range m, (((m:ℝ)-i)*(U i+V i)+((i:ℝ)+1)*(U (i+1)+V i))) =
      m*(∑ i∈range (m+1),U i)+((m:ℝ)+1)*(∑ i∈range m,V i) := by
  let f := fun i : ℕ ↦ (i:ℝ)*U i
  have localId (i : ℕ) : ((m:ℝ)-i)*(U i+V i)+((i:ℝ)+1)*(U (i+1)+V i)=
      (m:ℝ)*U i+((m:ℝ)+1)*V i+(f (i+1)-f i) := by dsimp [f]; push_cast; ring
  simp only [localId,sum_add_distrib,←mul_sum,sum_range_sub]
  rw [sum_range_succ]; dsimp [f]; simp; ring

/-- **The unique minimax gaps on an odd path alternate at ratio $1-1/m^2$.**
With $2m+1$ gaps, $m≥3$, and positive scale $t$, set $a=m^2t$ and $b=(m^2-1)t$.
Fix total length $(m+1)a+mb$. A nonnegative layout keeps every squared-gap erasure
cost at most $(m+1)a^2+mb^2+2ab$ exactly if each of its $m+1$ outer-parity gaps
is $a$ and each of its $m$ inner-parity gaps is $b$. All erasures at that layout
have the stated cost. Values outside the displayed gap indices are immaterial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Computational Problem 2.23, p. 24. Vadhan discusses sampling to estimate an average. This
minimax placement result concerns a protected path with one interior sample removed. -/
theorem spacing (m : ℕ) (hm : 3 ≤ m) (t : ℝ) (pos : 0 < t) :
    let a := (m:ℝ)^2*t; let b := ((m:ℝ)^2-1)*t
    let L := ((m:ℝ)+1)*a+m*b; let V := ((m:ℝ)+1)*a^2+m*b^2+2*a*b
    (∀ i<m,∀ r,loss m (fun _ ↦ a) (fun _ ↦ b) i r=V) ∧
      ∀ x y : ℕ → ℝ, ((∀ i≤m,0≤x i) ∧ (∀ i<m,0≤y i) ∧
        (∑ i∈range (m+1),x i)+(∑ i∈range m,y i)=L ∧
        ∀ i<m,∀ r,loss m x y i r≤V) ↔ (∀ i≤m,x i=a) ∧ (∀ i<m,y i=b) := by
  intro a b L V
  have mc : (2:ℝ)≤m := by exact_mod_cast (show 2 ≤ m by omega)
  have pa : 0≤a := mul_nonneg (sq_nonneg _) pos.le
  have pb : 0≤b := mul_nonneg (by nlinarith only [mc,sq_nonneg ((m:ℝ)-2)]) pos.le
  have att i r : loss m (fun _ ↦ a) (fun _ ↦ b) i r=V := by
    cases r <;> simp [loss,V]
  refine ⟨fun i _ r ↦ att i r,?_⟩
  intro x y; constructor
  · rintro ⟨_,_,tot,all⟩
    let u := fun i ↦ x i-a; let v := fun i ↦ y i-b
    let X := ∑ i∈range (m+1),u i; let Y := ∑ i∈range m,v i
    let P := ∑ i∈range (m+1),(u i)^2; let Q := ∑ i∈range m,(v i)^2
    let N := (m:ℝ)*((m:ℝ)+1)
    have zero : X+Y=0 := by
      dsimp [X,Y,u,v]
      simp [sum_sub_distrib] at *
      dsimp [L] at tot
      linarith only [tot]
    have expand (n : ℕ) (f : ℕ → ℝ) (c : ℝ) :
        (∑ i∈range n,(f i)^2)=(n:ℝ)*c^2+2*c*(∑ i∈range n,(f i-c))+
          ∑ i∈range n,(f i-c)^2 := by
      have cell i : (f i)^2=c^2+2*c*(f i-c)+(f i-c)^2 := by ring
      calc (∑ i∈range n,(f i)^2)=∑ i∈range n,(c^2+2*c*(f i-c)+(f i-c)^2) := sum_congr rfl (fun
          i _ ↦ cell i)
           _ = _ := by simp [sum_add_distrib,←mul_sum]
    let E := P+Q+2*a*X+2*b*Y
    let U := fun i ↦ 2*b*u i-(u i)^2; let W := fun i ↦ 2*a*v i-(v i)^2
    have edge i (hi : i<m) (r : Bool) : E+U (if r then i+1 else i)+W i≤0 := by
      have e := all i hi r; dsimp only [loss] at e
      rw [expand (m+1) x a,expand m y b,Nat.cast_add,Nat.cast_one] at e
      have cell (k : ℕ) : 2*b*u k+2*a*v i-(u k)^2-(v i)^2≤2*x k*y i-2*a*b := by
        dsimp [u,v]; nlinarith only [sq_nonneg (x k-a+(y i-b))]
      dsimp only [V] at e
      cases r <;> simp only [E,U,W,Bool.false_eq_true,ite_false,ite_true] at * <;>
        first | linarith only [e,cell i] | linarith only [e,cell (i+1)]
    have both i (hi : i∈range m) : ((m:ℝ)-i)*(U i+W i)+((i:ℝ)+1)*(U (i+1)+W i)≤-((m:ℝ)+1)*E := by
      have le : (i:ℝ)≤m := by exact_mod_cast (mem_range.mp hi).le
      have left := edge i (mem_range.mp hi) false; have right := edge i (mem_range.mp hi) true
      change E+U i+W i≤0 at left
      change E+U (i+1)+W i≤0 at right
      have l := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr le) left
      have r := mul_nonpos_of_nonneg_of_nonpos (show 0≤(i:ℝ)+1 by positivity) right
      linarith only [l,r]
    have sum := sum_le_sum (s:=range m) both; rw [coverage,sum_const,card_range,nsmul_eq_mul] at sum
    simp only [U,W,sum_sub_distrib,←mul_sum] at sum
    change (m:ℝ)*(2*b*X-P)+((m:ℝ)+1)*(2*a*Y-Q)≤ _ at sum
    have eq : N*a+m*b=N*b+((m:ℝ)+1)*a := by dsimp [N,a,b]; ring
    have cancel : (N*a+m*b)*X+(N*b+((m:ℝ)+1)*a)*Y=0 := by rw [eq,←mul_add,zero,mul_zero]
    have cap : (N-m)*P+(N-((m:ℝ)+1))*Q≤0 := by
      dsimp only [N] at cancel ⊢; dsimp only [E] at sum; linarith only [sum,cancel]
    have pP : 0≤P := sum_nonneg (fun i _ ↦ sq_nonneg _)
    have pQ : 0≤Q := sum_nonneg (fun i _ ↦ sq_nonneg _)
    have fac : 0<N-m ∧ 0<N-((m:ℝ)+1) := by
      dsimp [N]
      constructor <;> nlinarith only [mc,sq_nonneg ((m:ℝ)-2)]
    have eqP : P=0 := by
      apply le_antisymm _ pP; by_contra! g
      linarith only [cap,mul_pos fac.1 g,mul_nonneg fac.2.le pQ]
    have eqQ : Q=0 := by
      rw [eqP,mul_zero,zero_add] at cap
      exact le_antisymm (nonpos_of_mul_nonpos_right cap fac.2) pQ
    constructor
    · intro i hi
      have z := (sum_eq_zero_iff_of_nonneg (s:=range (m+1)) (fun j _ ↦ sq_nonneg (u j))).mp eqP
          i (mem_range.mpr (by omega))
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
    · intro i hi
      have z := (sum_eq_zero_iff_of_nonneg (s:=range m) (fun j _ ↦ sq_nonneg (v j))).mp eqQ i
          (mem_range.mpr hi)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
  · rintro ⟨ox,ey⟩
    have sx : ∀ i∈range (m+1),x i=a := fun i h ↦ ox i (Nat.le_of_lt_succ (mem_range.mp h))
    have sy : ∀ i∈range m,y i=b := fun i h ↦ ey i (mem_range.mp h)
    refine ⟨fun i h ↦ (ox i h) ▸ pa,fun i h ↦ (ey i h) ▸ pb,?_,?_⟩
    · rw [sum_congr rfl sx,sum_congr rfl sy]; simp [L]
    · intro i hi r
      dsimp [loss]
      rw [sum_congr rfl (fun j hj ↦ congrArg (·^2) (sx j hj)),sum_congr rfl (fun j hj ↦
          congrArg (·^2) (sy j hj))]
      rw [ey i hi,ox (i+1) (by omega),ox i hi.le]; cases r <;> simp [V]

end MathlibExt.Probability.OddPathErasedProbeSpacing
