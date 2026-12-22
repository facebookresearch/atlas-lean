/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Cell recovery from flat rectangle tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan considers uniform distributions on finite supports. The
centered rectangle-to-cell inverse modulus and its extremizer are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FixedRectangleCellAmplification
open Finset

/-- **Unnormalized contrast on a fixed-cardinality flat rectangle.** Dividing this
sum by the product of the two side sizes gives its mean under independent uniform
sampling from the two selected supports.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan uses flat finite sources. The rectangle contrast for a
centered two-label table is defined here. -/
def mass {I J : Type*} (x : I → J → ℝ) (s : Finset I) (t : Finset J) := ∑ i∈s,∑ j∈t,x i j

private theorem cell {I : Type*} [Fintype I] (x : I → ℝ) (i : I) (k : ℕ) (U : ℝ)
    (pk : 0 < k) (small : k < Fintype.card I) (center : ∑ j, x j = 0)
    (ok : ∀ T : Finset I,T.card=k → |∑ j∈T,x j|≤U) :
    |x i|≤((Fintype.card I:ℝ)-1)/(max (k:ℝ) (Fintype.card I-k))*U := by
  classical
  let T := univ.erase i; have n : T.card=Fintype.card I-1 := by simp [T]
  have total : (∑ j∈T,x j)= -x i := by
    have h := sum_erase_add univ x (mem_univ i); rw [center] at h; dsimp [T]; linarith
  have base (m : ℕ) (pm : 0<m) (lm : m≤T.card)
      (h : ∀ A : Finset I,A.card=m → |∑ j∈A,x j|≤U) : (m:ℝ)*|x i|≤T.card*U := by
    let S := T.powersetCard m; let c := (T.card-1).choose (m-1)
    have pc : 0<c := Nat.choose_pos (by omega)
    have counts j (hj : j∈T) : (S.filter (j∈·)).card=c := by
      have v := card_filter_powersetCard_subset {j} T m (singleton_subset_iff.mpr hj)
        (by simp; omega)
      simpa [S,c] using v
    have avg (f : I → ℝ) : (∑ A∈S,∑ j∈A,f j)=c*(∑ j∈T,f j) := by
      have row A (ha : A∈S) : (∑ j∈A,f j)=∑ j∈T,if j∈A then f j else 0 := by
        rw [←sum_filter]; congr 1; ext j; have sub := (mem_powersetCard.mp ha).1
        simp only [mem_filter]; exact ⟨fun h ↦ ⟨sub h,h⟩,And.right⟩
      rw [sum_congr rfl row,sum_comm,mul_sum]; apply sum_congr rfl; intro j hj
      rw [←sum_filter,sum_const,counts j hj,nsmul_eq_mul]
    have rat := avg (fun _ ↦ 1); have sz A (ha : A∈S) : A.card=m := (mem_powersetCard.mp ha).2
    simp only [sum_const,nsmul_eq_mul,mul_one] at rat
    have ct : (S.card:ℝ)*m=(c:ℝ)*T.card := by
      rw [←rat]; simp only [sum_congr rfl (fun A h ↦ congrArg ((↑) : ℕ → ℝ) (sz A h)),
        sum_const,nsmul_eq_mul]
    have v := abs_sum_le_sum_abs (fun A ↦ ∑ j∈A,x j) S
    rw [avg,total,abs_mul,abs_of_nonneg (Nat.cast_nonneg c),abs_neg] at v
    have z := sum_le_sum (fun A ha ↦ h A (sz A ha)); simp only [sum_const,nsmul_eq_mul] at z
    have e := v.trans z; have rc : (0:ℝ)<c := by exact_mod_cast pc
    apply le_of_mul_le_mul_left _ rc
    nlinarith only [mul_nonneg (sub_nonneg.mpr e) (show (0:ℝ)≤m by positivity),congrArg (·*U) ct]
  have first := base k pk (by omega) ok
  have second := base (Fintype.card I-k) (by omega) (by omega) (by
    intro A ca; have cc : (univ\A).card=k := by
      rw [card_sdiff_of_subset (subset_univ A),card_univ,ca]; omega
    have h := sum_sdiff (f:=x) (subset_univ A); rw [center] at h
    have e : (∑ j∈univ\A,x j)= -(∑ j∈A,x j) := by linarith
    have z := ok (univ\A) cc; rwa [e,abs_neg] at z)
  have nk : (0:ℝ)<(k:ℝ) := by exact_mod_cast pk
  have bound : max (k:ℝ) (Fintype.card I-k)*|x i|≤T.card*U := by
    rw [Nat.cast_sub small.le] at second; rcases le_total (k:ℝ) (Fintype.card I-k) with l|l
    · rwa [max_eq_right l]
    · rwa [max_eq_left l]
  rw [n,Nat.cast_sub (by omega),Nat.cast_one] at bound
  have pos := nk.trans_le (le_max_left (k:ℝ) (Fintype.card I-k))
  rw [div_mul_eq_mul_div]; apply (le_div_iff₀ pos).mpr; simpa only [mul_comm |x i|] using bound

/-- **The largest hidden cell under all fixed-size rectangle mean tests is attained.**
Use a finite rectangular array with every row and column sum zero. Both side sizes
are positive and strictly below their own population sizes. If every allowed absolute
rectangle mean is at most one, the greatest possible absolute value at any specified
cell is the product of the displayed one-dimensional factors. Thus crossing half
the population changes the formula independently on each side. No table positivity
is assumed for this signed contrast. For side sizes at least two, the one-sided
factor strictly improves on $2k-1$ away from the half-population case.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan models flat sources by uniform sampling on finite supports.
The sharp centered cell inverse modulus for product-flat rectangles is derived here. -/
theorem sharp {I J : Type*} [Fintype I] [Fintype J]
    (i : I) (j : J) (k l : ℕ) (left : 0 < k ∧ k < Fintype.card I)
    (right : 0 < l ∧ l < Fintype.card J) :
    let amp := fun (n s : ℕ) ↦ ((n:ℝ)-1)*(s:ℝ)/max (s:ℝ) ((n:ℝ)-s)
    let ok := fun (x : I → J → ℝ) ↦ (∀ i,∑ j,x i j=0) ∧ (∀ j,∑ i,x i j=0) ∧
      ∀ (S : Finset I) (T : Finset J),S.card=k → T.card=l → |mass x S T|≤(k:ℝ)*l
    IsGreatest {z | ∃ x,ok x ∧ z=|x i j|} (amp (Fintype.card I) k*amp (Fintype.card J) l) ∧
      (2≤k → 2*k≠Fintype.card I → amp (Fintype.card I) k<2*(k:ℝ)-1) := by
  classical
  intro amp ok
  let h := fun (n s : ℕ) ↦ max (s:ℝ) ((n:ℝ)-s)
  have hi : 0<h (Fintype.card I) k :=
    (show (0:ℝ)<k by exact_mod_cast left.1).trans_le (le_max_left ..)
  have hj : 0<h (Fintype.card J) l :=
    (show (0:ℝ)<l by exact_mod_cast right.1).trans_le (le_max_left ..)
  let f := fun a : I ↦ (if a=i then (Fintype.card I:ℝ) else 0)-1
  let g := fun b : J ↦ (if b=j then (Fintype.card J:ℝ) else 0)-1
  let K := (k:ℝ)*l/(h (Fintype.card I) k*h (Fintype.card J) l)
  let x := fun a b ↦ K*f a*g b
  have kpos : 0<K := by
    dsimp [K]; apply div_pos _ (mul_pos hi hj); exact_mod_cast Nat.mul_pos left.1 right.1
  have row : ∑ a,f a=0 := by simp [f,sum_sub_distrib]
  have col : ∑ b,g b=0 := by simp [g,sum_sub_distrib]
  have span (n m : ℕ) (ord : m<n) (b : Bool) : |(if b then (n:ℝ) else 0)-m|≤h n m := by
    cases b <;> simp [h,abs_of_nonneg,sub_nonneg.mpr (show (m:ℝ)≤n by exact_mod_cast ord.le)]
  refine And.intro ?_ (by
    intro k2 ne; dsimp only [amp]; apply (div_lt_iff₀ hi).mpr; dsimp only [h]
    have pk : (1:ℝ)<k := by exact_mod_cast (show 1<k by omega)
    rcases lt_or_gt_of_ne ne with less|more
    · have v : 2*(k:ℝ)<Fintype.card I := by exact_mod_cast less
      rw [max_eq_right (by linarith)]
      nlinarith only [mul_pos (sub_pos.mpr pk) (sub_pos.mpr v)]
    · have v : (Fintype.card I:ℝ)<2*k := by exact_mod_cast more
      rw [max_eq_left (by linarith)]
      nlinarith only [mul_pos (sub_pos.mpr v) (show (0:ℝ)<k by linarith)])
  constructor
  · refine ⟨x,⟨?_,?_,?_⟩,?_⟩
    · intro a; dsimp [x]; rw [←mul_sum,col,mul_zero]
    · intro b; dsimp [x]; simp only [←sum_mul,←mul_sum,row,mul_zero,zero_mul]
    · intro S T cs ct; dsimp only [mass,x]; simp only [←mul_sum,←sum_mul]
      rw [abs_mul,abs_mul,abs_of_pos kpos]
      have A := span _ _ left.2 (decide (i∈S)); have B := span _ _ right.2 (decide (j∈T))
      have a : |∑ a∈S,f a|≤h (Fintype.card I) k := by simpa [f,sum_sub_distrib,cs] using A
      have b : |∑ b∈T,g b|≤h (Fintype.card J) l := by simpa [g,sum_sub_distrib,ct] using B
      have z := mul_le_mul a b (abs_nonneg _) hi.le
      have eq : K*(h (Fintype.card I) k*h (Fintype.card J) l)=(k:ℝ)*l :=
        div_mul_cancel₀ _ (mul_ne_zero hi.ne' hj.ne')
      rw [mul_assoc,←eq]; exact mul_le_mul_of_nonneg_left z kpos.le
    · have ni : (1:ℝ)≤Fintype.card I := by exact_mod_cast (show 1≤Fintype.card I by omega)
      have nj : (1:ℝ)≤Fintype.card J := by exact_mod_cast (show 1≤Fintype.card J by omega)
      simp only [x,f,g,ite_true,abs_mul,abs_of_pos kpos,abs_of_nonneg (sub_nonneg.mpr ni),
        abs_of_nonneg (sub_nonneg.mpr nj)]
      dsimp only [amp,K,h]; ring
  · rintro _ ⟨y,⟨rows,cols,obs⟩,rfl⟩
    have slices (T : Finset J) (t : T.card=l) : |∑ b∈T,y i b|≤
        ((Fintype.card I:ℝ)-1)/(h (Fintype.card I) k)*((k:ℝ)*l) := by
      apply cell (fun a ↦ ∑ b∈T,y a b) _ k _ left.1 left.2
      · rw [sum_comm]; simp only [cols,sum_const_zero]
      · exact fun S cs ↦ obs S T cs t
    have z := cell (y i) j l _ right.1 right.2 (rows i) slices
    dsimp only [amp,h] at *; convert z using 1; ring

end MathlibExt.InformationTheory.FixedRectangleCellAmplification
