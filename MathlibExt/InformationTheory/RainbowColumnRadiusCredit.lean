/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Radius credits for rainbow columns

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§5.1.1, Definition 5.2, p. 133. Vadhan defines symbolwise Hamming distance. The additional-budget
question for one common received word is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RainbowColumnRadiusCredit
open Finset

/-- **Least sum of three symbol mismatches in one received column.**
For three input symbols, this cost is zero if all coincide, one if exactly two
coincide and two when all differ. It concerns one common received symbol and does
not require a binary alphabet or distinct symbols at every coordinate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§5.1.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance. This integer column
cost totals three unnormalized Hamming discrepancies. -/
def toll {A : Type*} [DecidableEq A] (x y z : A) : ℕ :=
  if x=y then (if x=z then 0 else 1) else if x=z ∨ y=z then 1 else 2

private def m {A : Type*} [DecidableEq A] (x y : A) : ℕ := if x=y then 0 else 1

private def e {A : Type*} [DecidableEq A] (x y z : A) : ℕ := if y=z ∧ x≠y then 1 else 0
private def allDiff {A : Type*} (x y z : A) := x≠y ∧ x≠z ∧ y≠z

private theorem majority {A : Type*} [DecidableEq A] (x y z : A) (no : ¬ allDiff x y z) :
    let c := if y=z then y else x
    m x c=e x y z ∧ m y c=e y z x ∧ m z c=e z x y := by
  dsimp only [allDiff] at no
  intro c; dsimp only [m,e,c]; split_ifs <;> grind only

/-- **Only the total extra radius matters in a genuinely underfunded three-word panel.**
Take three words on any finite set of positions, over an alphabet with decidable
equality. Each pair's Hamming distance fits the sum of its original budgets. Assume
the three original radii together fall strictly short of the sum of the column costs
above. For any three nonnegative integer credits, one word fits all enlarged radii
if and only if their total covers that shortfall. The strict case cannot arise on a
binary alphabet. Credits do not have to be divided according to the pairwise distances.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§5.1.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of
disagreeing positions; the unnormalized counts here are local. All three pairwise budgets already
fit and the additional cost is for one common center. -/
theorem credit {I A : Type*} [Fintype I] [DecidableEq A] (x y z : I → A)
    (a b c u v w : ℕ) :
    let d := fun (f g : I → A) ↦ ∑ i,if f i=g i then 0 else 1
    let T := ∑ i,toll (x i) (y i) (z i)
    d x y≤a+b → d y z≤b+c → d z x≤c+a → a+b+c<T →
      ((∃ f,d x f≤a+u ∧ d y f≤b+v ∧ d z f≤c+w) ↔ T-(a+b+c)≤u+v+w) := by
  classical
  intro d T xy yz zx short
  let A₁ := fun i ↦ e (x i) (y i) (z i); let A₂ := fun i ↦ e (y i) (z i) (x i)
  let A₃ := fun i ↦ e (z i) (x i) (y i); let S := univ.filter (fun i ↦ allDiff (x i) (y i) (z i))
  let B := fun i ↦ if i∈S then 1 else 0
  have ind i : i∈S ↔ allDiff (x i) (y i) (z i) := by simp [S]
  have eqs i : m (x i) (y i)=A₁ i+A₂ i+B i ∧ m (y i) (z i)=A₂ i+A₃ i+B i ∧
      m (z i) (x i)=A₃ i+A₁ i+B i ∧ toll (x i) (y i) (z i)=A₁ i+A₂ i+A₃ i+2*B i := by
    dsimp [m,A₁,A₂,A₃,e,B,toll]; simp only [ind,allDiff]; split_ifs <;> grind
  have bs : (∑ i,B i)=S.card := by simp [B]
  have dist f g : d f g=∑ i,m (f i) (g i) := rfl
  rw [dist] at xy yz zx; simp_rw [fun i ↦ (eqs i).1,sum_add_distrib,bs] at xy
  simp_rw [fun i ↦ (eqs i).2.1,sum_add_distrib,bs] at yz
  simp_rw [fun i ↦ (eqs i).2.2.1,sum_add_distrib,bs] at zx
  have total : T=(∑ i,A₁ i)+(∑ i,A₂ i)+(∑ i,A₃ i)+2*S.card := by
    simp only [T,fun i ↦ (eqs i).2.2.2,sum_add_distrib,←mul_sum,bs]
  constructor
  · rintro ⟨f,hx,hy,hz⟩
    have lb i : toll (x i) (y i) (z i)≤m (x i) (f i)+m (y i) (f i)+m (z i) (f i) := by
      dsimp [toll,m]; split_ifs <;> grind
    have sum := sum_le_sum (s:=univ) (fun i _ ↦ lb i); simp only [sum_add_distrib,←dist] at sum
    change T≤_ at sum; omega
  · intro cash
    let p := (∑ i,A₁ i)+S.card-(a+u); let q := (∑ i,A₂ i)+S.card-(b+v)
    let r := (∑ i,A₃ i)+S.card-(c+w)
    have afford : p+q+r≤S.card := by dsimp [p,q,r]; omega
    obtain ⟨P,pS,pp⟩ := S.exists_subset_card_eq (show p≤S.card by omega)
    have rest := card_sdiff_of_subset pS
    obtain ⟨Q,qS,qq⟩ := (S\P).exists_subset_card_eq (show q≤(S\P).card by omega)
    have qs : Q⊆S := fun i hi ↦ (mem_sdiff.mp (qS hi)).1
    have dis : Disjoint P Q := disjoint_left.mpr (fun i pi qi ↦ (mem_sdiff.mp (qS qi)).2 pi)
    let R := S\(P∪Q)
    have rr : R.card=S.card-(p+q) := by
      dsimp [R]; rw [card_sdiff_of_subset (union_subset pS qs),card_union_of_disjoint dis,pp,qq]
    let f := fun i ↦ if i∈S then if i∈P then x i else if i∈Q then y i else z i else
      if y i=z i then y i else x i
    have cells i : m (x i) (f i)+(if i∈P then 1 else 0)=A₁ i+B i ∧
        m (y i) (f i)+(if i∈Q then 1 else 0)=A₂ i+B i ∧
        m (z i) (f i)+(if i∈R then 1 else 0)=A₃ i+B i := by
      have d0 : i∈P → i∉Q := fun hp hq ↦ disjoint_left.mp dis hp hq
      have p0 : i∈P → i∈S := fun h ↦ pS h
      have q0 : i∈Q → i∈S := fun h ↦ qs h
      by_cases rainbow : i∈S
      · obtain ⟨xy,xz,yz⟩ := (ind i).mp rainbow
        dsimp only [m,f,A₁,A₂,A₃,B,e,R]
        by_cases pin : i∈P
        · have qout := d0 pin
          simp [rainbow,pin,qout,xy,yz,Ne.symm xy,Ne.symm xz]
        · by_cases qin : i∈Q <;>
            simp [rainbow,pin,qin,xy,xz,yz,Ne.symm xz,Ne.symm yz]
      · have pin : i∉P := fun hp ↦ rainbow (p0 hp)
        have qin : i∉Q := fun hq ↦ rainbow (q0 hq)
        have no := (ind i).not.mp rainbow
        simpa only [f,B,A₁,A₂,A₃,R,mem_sdiff,rainbow,pin,qin,false_and,ite_false,add_zero]
          using majority (x i) (y i) (z i) no
    have calcD (g : I → A) (U : Finset I) (F : I → ℕ)
        (h : ∀ i,m (g i) (f i)+(if i∈U then 1 else 0)=F i+B i) : d g f+U.card=(∑ i,F i)+S.card := by
      have l := sum_congr (s₁:=univ) rfl (fun i _ ↦ h i); simpa [sum_add_distrib,bs,←dist] using l
    have X := calcD x P A₁ (fun i ↦ (cells i).1); have Y := calcD y Q A₂ (fun i ↦ (cells i).2.1)
    have Z := calcD z R A₃ (fun i ↦ (cells i).2.2)
    dsimp only [p,q,r] at pp qq rr afford
    exact ⟨f,by omega,by omega,by omega⟩

end MathlibExt.InformationTheory.RainbowColumnRadiusCredit
