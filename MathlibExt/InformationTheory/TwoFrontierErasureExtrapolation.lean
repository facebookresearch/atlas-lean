/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two-sided extrapolation from surviving affine symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomial evaluation words. The real noisy probe
geometry and the two-frontier erasure-robust spacing theorem are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.TwoFrontierErasureExtrapolation

/-- **Larger extrapolation error at the two frontiers from a surviving pair.**
The targets are $-1,1$. An unknown affine word has values of magnitude at most one
at the two retained keys $x<y$ inside that interval (subtract the nominal fit for
unit reading errors). Opposite endpoint errors attain its largest prediction error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomial evaluations as code symbols. The
two-frontier unit-error score for affine words is defined here. -/
noncomputable def fee (x y : ℝ) := max ((2+x+y)/(y-x)) ((2-x-y)/(y-x))

/-- **Two opposed exterior targets force geometric spacing separately on each half.**
Fix $2m+1$ probes including both endpoints $1-r^m,r^m-1$, with $m>0$ and $1<r$,
$r^m<2$. Require strict increase. Any two probes can be the only survivors. The
smallest possible worst pair score is $(r+1)/(r-1)$. Bounding all scores by this
value forces the unique grid displayed below: its center is zero and its distances
from the opposite frontier form a geometric progression on each half. The extremal
score is attained by a pair, not merely approached in a limiting design.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan defines evaluation codes. This erasure-robust two-sided
extrapolation design on a real interval is derived here. -/
theorem design (m : ℕ) (r : ℝ) (pm : 0 < m) (rate : 1 < r) (inside : r ^ m < 2) :
    let G := fun i : ℕ ↦ if i ≤ m then 1-r^(m-i) else r^(i-m)-1
    let legal := fun x : ℕ → ℝ ↦ x 0=1-r^m ∧ x (2*m)=r^m-1 ∧ ∀ i<2*m,x i<x (i+1)
    let ok := fun x T ↦ ∀ i j : ℕ,i<j → j≤2*m → fee (x i) (x j)≤T
    let T := (r+1)/(r-1)
    (∀ i≤2*m, -1<G i ∧ G i<1) ∧ legal G ∧ ok G T ∧ (∃ i<2*m,fee (G i) (G (i+1))=T) ∧
      ∀ x,legal x → (ok x T ↔ ∀ i≤2*m,x i=G i) := by
  intro G legal ok T; have pr := zero_lt_one.trans rate; have den := sub_pos.mpr rate
  have pair x y (xy : x<y) : fee x y≤T ↔ r*(1+x)≤1+y ∧ r*(1-y)≤1-x := by
    dsimp only [fee,T]
    rw [max_le_iff,div_le_div_iff₀ (sub_pos.mpr xy) den,div_le_div_iff₀ (sub_pos.mpr xy) den]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  have L i (h : i ≤ m) : G i=1-r^(m-i) := ite_eq_left h
  have R i (h : m ≤ i) : G i=r^(i-m)-1 := by
    rcases h.eq_or_lt with v|v
    · subst i; simp [G]
    · exact ite_eq_right (not_le.mpr v)
  have adj i (h : i<2*m) : G i<G (i+1) ∧ r*(1+G i)≤1+G (i+1) ∧ r*(1-G (i+1))≤1-G i := by
    by_cases v : i<m
    · rw [L i v.le,L (i+1) (by omega),show m-i=m-(i+1)+1 by omega,pow_succ]
      have z : 1≤r^(m-(i+1)) := one_le_pow₀ rate.le
      have u := mul_pos (sub_pos.mpr rate) (pow_pos pr (m-(i+1)))
      have w := mul_nonneg (sub_nonneg.mpr z)
        (show 0≤r^2-1 by nlinarith only [mul_pos den (by linarith : 0<r+1)])
      constructor
      · nlinarith only [u]
      · constructor <;> nlinarith only [w,sq_nonneg (r-1)]
    · rw [R i (by omega),R (i+1) (by omega),show i+1-m=(i-m)+1 by omega,pow_succ]
      have z := one_le_pow₀ (n:=i-m) rate.le
      have u := mul_pos den (pow_pos pr (i-m))
      have w := mul_nonneg (sub_nonneg.mpr z)
        (show 0≤r^2-1 by nlinarith only [mul_pos den (by linarith : 0<r+1)])
      constructor
      · nlinarith only [u]
      · constructor <;> nlinarith only [w,sq_nonneg (r-1)]
  have leg : legal G := by exact ⟨by simp [G],by rw [R _ (by omega),show 2*m-m=m by omega],
      fun i h ↦ (adj i h).1⟩
  have across (x : ℕ → ℝ) (h : legal x) i j (l : i≤j) (u : j≤2*m) : x i≤x j := by
    induction j with
    | zero =>
      have z : i=0 := by omega
      subst i; rfl
    | succ j ih => rcases lt_or_eq_of_le l with v|v
                   · exact (ih (by omega) (by omega)).trans (h.2.2 j (by omega)).le
                   · rw [v]
  have bound : ok G T := by
    intro i j ij last; have v := across G leg (i+1) j (by omega) last; have h := adj i (by omega)
    apply (pair _ _ (h.1.trans_le v)).mpr; constructor
    · linarith only [v,h.2.1]
    · nlinarith only [h.2.2,mul_nonneg pr.le (sub_nonneg.mpr v)]
  refine ⟨?_,leg,bound,?_,?_⟩
  · intro i hi
    have a := across G leg 0 i (Nat.zero_le _) hi
    have b := across G leg i (2*m) hi le_rfl
    rw [leg.1] at a; rw [leg.2.1] at b; constructor <;> linarith
  · refine ⟨0,by omega,le_antisymm (bound 0 1 (by omega) (by omega)) ?_⟩
    apply le_trans _ (le_max_right ..); change T≤(2-G 0-G 1)/(G 1-G 0)
    apply (div_le_div_iff₀ den (sub_pos.mpr (adj 0 (by omega)).1)).mpr
    rw [L _ (by omega),L _ (by omega),Nat.sub_zero,show m=(m-1)+1 from by omega]
    simp only [Nat.add_sub_cancel,pow_succ]
    ring_nf
    rfl
  · intro x legalX; constructor
    · intro fits
      have cons i (hi : i<2*m) := (pair _ _ (legalX.2.2 i hi)).mp
        (fits i (i+1) (by omega) (by omega))
      have chain i h (endH : i+h≤2*m) : r^h*(1+x i)≤1+x (i+h) ∧ r^h*(1-x (i+h))≤1-x i := by
        induction h with
        | zero => simp
        | succ h ih => have e := ih (by omega); have v := cons (i+h) (by omega)
                       rw [pow_succ]; simp only [Nat.add_succ]; constructor
                       · nlinarith only [v.1,mul_nonneg pr.le (sub_nonneg.mpr e.1)]
                       · nlinarith only [e.2,mul_nonneg (pow_pos pr h).le (sub_nonneg.mpr v.2)]
      have a := (chain 0 m (by omega)).2; have b := (chain m m (by omega)).1
      rw [Nat.zero_add,legalX.1] at a; rw [show m+m=2*m by omega,legalX.2.1] at b
      have pmr := pow_pos pr m; have mid : x m=0 := by nlinarith only [a,b,pmr]
      intro i hi; by_cases il : i ≤ m
      · rw [L _ il]; have a := (chain 0 i (by omega)).2; have b := (chain i (m-i) (by omega)).2
        rw [Nat.zero_add,legalX.1] at a; rw [show i+(m-i)=m by omega,mid,sub_zero] at b
        rw [show m=i+(m-i) by omega,pow_add] at a
        have z := le_of_mul_le_mul_left (by linarith only [a] : r^i*(1-x i)≤r^i*r^(m-i))
          (pow_pos pr i)
        linarith only [b,z]
      · rw [R _ (by omega)]
        have a := (chain m (i-m) (by omega)).1
        have b := (chain i (2*m-i) (by omega)).1
        rw [show m+(i-m)=i by omega,mid,add_zero,mul_one] at a
        have powm : r^m=r^(2*m-i)*r^(i-m) := by rw [←pow_add]; congr 1; omega
        rw [show i+(2*m-i)=2*m by omega,legalX.2.1,powm] at b
        have z := le_of_mul_le_mul_left
          (by linarith only [b] : r^(2*m-i)*(1+x i)≤r^(2*m-i)*r^(i-m)) (pow_pos pr _)
        linarith only [a,z]
    · intro eq i j h u; rw [eq i (by omega),eq j u]; exact bound i j h u

end MathlibExt.InformationTheory.TwoFrontierErasureExtrapolation
