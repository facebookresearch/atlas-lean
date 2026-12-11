/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.Digits
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Five explicit digit expansions in the three-adic integers

## References

* K. Buzzard, [*L-functions*, Sheet 1](https://www.ma.imperial.ac.uk/~buzzard/maths/teaching/08Aut/Tate/exsht1.pdf),
  24 October 2008, problem 11, p. 2.
-/

namespace MetaMathlibExt
open PadicInt
private lemma shift {a b : ℤ_[3]} {d : ℕ} (hd : d < 3) (h : a = d + 3 * b) :
    a.padicDigit 0=d ∧ ∀ n, a.padicDigit (n+1)=b.padicDigit n := by
  have aux (n : ℕ) : a.appr (n+1)=d+3*b.appr n := by
    have ht := b.appr_lt n
    have H : d+3*b.appr n < 3^(n+1) := by rw [pow_succ]; omega
    have HE := zmod_congr_of_sub_mem_span (n+1) a _ (d+3*b.appr n) (a.appr_spec _) (by
      rw [Ideal.mem_span_singleton]; obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (b.appr_spec n)
      refine ⟨c,?_⟩; rw [h,pow_succ]; push_cast; linear_combination 3*hc)
    have HH := congrArg ZMod.val HE
    simpa only [ZMod.val_natCast_of_lt H,ZMod.val_natCast_of_lt (a.appr_lt _)] using HH
  constructor
  · simpa [PadicInt.padicDigit,PadicInt.appr] using aux 0
  · intro n; have ha := a.appr_succ_eq (n+1); have hb := b.appr_succ_eq n
    rw [aux,aux,hb,pow_succ] at ha
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3^n)
    nlinarith only [ha]

private def idx (n : ℕ) : Fin 8 := if h : n<4 then ⟨n,by omega⟩ else ⟨4+n%4,by omega⟩
private def nxt (j : Fin 8) : Fin 8 := if h : j.val<7 then ⟨j.val+1,by omega⟩ else 4
private def num : Fin 5 → Fin 8 → ℤ := ![
  ![200,60,20,0,0,0,0,0],![-200,-80,-40,-20,-20,-20,-20,-20],
  ![-10,-10,-10,-10,-10,-10,-10,-10],![5,-5,-15,-5,-15,-5,-15,-5],![4,-12,-4,-8,-16,-12,-4,-8]]
private def ds : Fin 5 → Fin 8 → ℕ := ![![1,0,1,0,0,0,0,0],![2,2,1,2,2,2,2,2],![1,1,1,1,1,1,1,1],
  ![1,2,0,2,0,2,0,2],![2,0,1,2,1,0,1,2]]

/-- **Three-adic digit streams of five rational numbers.**
Read digits from the units place upwards, starting at index zero. The digits of $10$ are
$1,0,1$ followed by zeros, and those of $-10$ are $2,2,1$ followed by twos. The digits of
$-1/2$ are all ones. For $1/4$ the initial digit is one and the tail repeats $2,0$; for
$1/5$ the initial digit is two and the tail repeats $0,1,2,1$. The denominators here are
units in the three-adic integers.

Source: posed as an exercise in K. Buzzard, [*L-functions*, Sheet 1](https://www.ma.imperial.ac.uk/~buzzard/maths/teaching/08Aut/Tate/exsht1.pdf),
problem 11, p. 2. The explicit digit sequences are derived here. -/
public theorem three_adic_five_rational_digit_streams :
    ∃ h q f : ℤ_[3], 2*h= -1 ∧ 4*q=1 ∧ 5*f=1 ∧ ∀ n : ℕ,
      (10:ℤ_[3]).padicDigit n=(if n=0 ∨ n=2 then 1 else 0) ∧
      (-10:ℤ_[3]).padicDigit n=(if n=2 then 1 else 2) ∧ h.padicDigit n=1 ∧
      q.padicDigit n=(if n=0 then 1 else if n%2=1 then 2 else 0) ∧
      f.padicDigit n=(if n=0 then 2 else if n%4=1 then 0 else if n%4=3 then 2 else 1) := by
  obtain ⟨v,hv⟩ : IsUnit (20:ℤ_[3]) := isUnit_iff.mpr (norm_natCast_eq_one_iff.mpr (by decide))
  let u : ℤ_[3] := ↑v⁻¹
  have hu : 20*u=1 := hv ▸ v.mul_inv
  let a (i : Fin 5) (n : ℕ) : ℤ_[3] := (num i (idx n):ℤ_[3])*u
  have hn (n : ℕ) : idx (n+1)=nxt (idx n) := by
    by_cases h : n<4
    · interval_cases n <;> decide
    · have h₂ : ¬n+1<4 := by omega
      apply Fin.ext; simp [idx,nxt,h,h₂]; split_ifs <;> dsimp <;> omega
  have HR : ∀ (i : Fin 5) (j : Fin 8), num i j=20*(ds i j:ℤ)+3*num i (nxt j) := by decide
  have step (i : Fin 5) (n : ℕ) : a i n=ds i (idx n)+3*a i (n+1) := by
    have h := congrArg (fun z : ℤ ↦ (z:ℤ_[3])) (HR i (idx n)); push_cast at h
    dsimp only [a]; rw [hn]; linear_combination u*h+(ds i (idx n):ℤ_[3])*hu
  have digit (i : Fin 5) (n t : ℕ) : (a i t).padicDigit n=ds i (idx (t+n)) := by
    have S (s : ℕ) := shift ((show ∀ i j, ds i j<3 by decide) i (idx s)) (step i s)
    induction n generalizing t with
    | zero => simpa using (S t).1
    | succ n ih => rw [(S t).2,ih]; congr 2; omega
  have hd i n := digit i n 0
  simp only [zero_add] at hd
  have e₀ : a 0 0=10 := by change 200*u=10; linear_combination 10*hu
  have e₁ : a 1 0= -10 := by change (-200)*u= -10; linear_combination -10*hu
  refine ⟨a 2 0,a 3 0,a 4 0,?_,?_,?_,?_⟩
  · change 2*((-10)*u)= -1; linear_combination -hu
  · change 4*(5*u)=1; linear_combination hu
  · change 5*(4*u)=1; linear_combination hu
  · intro n; rw [← e₁,← e₀,hd,hd,hd,hd,hd]
    by_cases h : n<4
    · interval_cases n <;> decide
    · have h0 : n≠0 := by omega
      have h2 : n≠2 := by omega
      have H : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
      rcases H with e|e|e|e
      · have he : idx n=4 := Fin.ext (by simp [idx,h,e])
        rw [he]; norm_num [ds,h0,h2,e,show n%2=0 by omega]
      · have he : idx n=5 := Fin.ext (by simp [idx,h,e])
        rw [he]; norm_num [ds,h0,h2,e,show n%2=1 by omega]
      · have he : idx n=6 := Fin.ext (by simp [idx,h,e])
        rw [he]; norm_num [ds,h0,h2,e,show n%2=0 by omega]
      · have he : idx n=7 := Fin.ext (by simp [idx,h,e])
        rw [he]; norm_num [ds,h0,h2,e,show n%2=1 by omega]

end MetaMathlibExt
