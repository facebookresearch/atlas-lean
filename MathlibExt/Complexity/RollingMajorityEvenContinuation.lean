/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **Even flip continuations locate both ends of a hidden rolling-majority width range.**
Choose a component with positive mass, then use independent binary votes of its fixed
bias $0<p<1$ throughout the record. Each window of $2k+1$ votes announces its majority
and slides by one position. In a streak of changes the departing votes alternate and
their replacements are opposite. The first window must be within one vote of balance.
Once the changing segment covers a window, only completely alternating words remain.
For $2a+1$ changes the two possible starting signs contribute equally; for $2a+2$ they
pool as shown below. Given the odd streak, the chance it continues is exactly one fourth
when all half-widths exceed $a$, and exactly one half when none do. A mixture spanning
the cutoff lies strictly between. Thus the first depth leaving the lower boundary and
the first reaching the upper one determine the minimum and maximum half-widths, even
when bias and width are dependent. Here a bit takes the integer value zero or one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent product sampling. The
forced bits in a changing window and the continuation bounds are derived here. -/
theorem rolling_majority_even_continuation {I : Type*} [Fintype I] [Nonempty I]
    (K : I → ℕ) (p w : I → ℝ) (hw : ∀ i, 0 < w i)
    (bias : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) :
    let odd := fun i a => 2 * (((2*(K i-a)).choose (K i-a) : ℕ) : ℝ)*
      (p i*(1-p i))^(K i+a+1)
    let even := fun i a => ((((2*(K i-a)-1).choose (K i-a-1) : ℕ) : ℝ))*
      (p i*(1-p i))^(K i+a+1)
    let F := fun a => (∑ i,w i*even i a)/(∑ i,w i*odd i a)
    (∀ (b z : ℕ → ℤ) (k n : ℕ),0<n → (∀ t,0≤b t ∧ b t≤1) →
      (∀ t<n,z (t+1)+b t=z t+b (t+2*k+1)) →
      ((∀ t<n,(k<z t ↔ ¬k<z (t+1))) ↔ z 0=(k:ℤ)+b 0 ∧
        (∀ t<n,b (t+2*k+1)=1-b t) ∧ ∀ t,t+1<n → b (t+1)=1-b t)) ∧
      (∀ a,F a∈Set.Icc (1/4:ℝ) (1/2) ∧ (F a=1/4 ↔ ∀ i,a<K i) ∧
        (F a=1/2 ↔ ∀ i,K i≤a)) ∧
      ∀ a,(∃ i,K i≤a) → (∃ j,a<K j) → F a∈Set.Ioo (1/4:ℝ) (1/2) := by
  classical
  intro odd even F
  have positive i a : 0<w i*odd i a := by
    dsimp only [odd]; have cp := Nat.choose_pos (show K i-a≤2*(K i-a) by omega)
    positivity [hw i,(bias i).1,sub_pos.mpr (bias i).2]
  have early i a (lt : a<K i) : 4*even i a=odd i a := by
    obtain ⟨r,hr⟩ : ∃ r,K i-a=r+1 := ⟨K i-a-1,by omega⟩
    have mirror : (2*r+1).choose (r+1)=(2*r+1).choose r := by
      have e := Nat.choose_symm (show r≤2*r+1 by omega)
      simpa only [show 2*r+1-r=r+1 by omega] using e
    have split : (2*(r+1)).choose (r+1)=2*((2*r+1).choose r) := by
      rw [show 2*(r+1)=(2*r+1)+1 by omega,Nat.choose_succ_succ,mirror]; omega
    dsimp only [even,odd]; rw [hr,show 2*(r+1)-1=2*r+1 by omega,split]
    simp only [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat]; ring
  have late i a (le : K i≤a) : 2*even i a=odd i a := by simp [even,odd,Nat.sub_eq_zero_of_le le]
  have raw a : 0<∑ i,w i*odd i a := sum_pos (fun i _ => positive i a) univ_nonempty
  have both a : F a∈Set.Icc (1/4:ℝ) (1/2) ∧ (F a=1/4 ↔ ∀ i,a<K i) ∧
      (F a=1/2 ↔ ∀ i,K i≤a) := by
    let L := fun i => w i*(4*even i a-odd i a)
    let U := fun i => w i*(odd i a-2*even i a)
    have cells i : 0≤L i ∧ 0≤U i ∧ (L i=0 ↔ a<K i) ∧ (U i=0 ↔ K i≤a) := by
      dsimp only [L,U]; rcases le_or_gt (K i) a with le|lt
      · have e := late i a le; have q := positive i a
        have lo : 0<w i*(4*even i a-odd i a) := by nlinarith only [q,congrArg (w i * ·) e]
        have zero : w i*(odd i a-2*even i a)=0 := by rw [←e,sub_self,mul_zero]
        exact ⟨lo.le,zero.ge,iff_of_false lo.ne' (not_lt_of_ge le),iff_of_true zero le⟩
      · have e := early i a lt; have q := positive i a
        have up : 0<w i*(odd i a-2*even i a) := by nlinarith only [q,congrArg (w i * ·) e]
        have zero : w i*(4*even i a-odd i a)=0 := by rw [e,sub_self,mul_zero]
        exact ⟨zero.ge,up.le,iff_of_true zero lt,iff_of_false up.ne' (not_le_of_gt lt)⟩
    have l : (∑ i,L i)=4*(∑ i,w i*even i a)-(∑ i,w i*odd i a) := by
      dsimp only [L]; simp only [mul_sub,sum_sub_distrib,mul_sum]; congr 1
      apply sum_congr rfl; intros; ring
    have u : (∑ i,U i)=(∑ i,w i*odd i a)-2*(∑ i,w i*even i a) := by
      dsimp only [U]; simp only [mul_sub,sum_sub_distrib,mul_sum]; congr 1
      apply sum_congr rfl; intros; ring
    have pos := raw a; have low := sum_nonneg fun i (_ : i∈univ) => (cells i).1
    have high := sum_nonneg fun i (_ : i∈univ) => (cells i).2.1
    have eqL := sum_eq_zero_iff_of_nonneg (s:=univ) (fun i _ => (cells i).1)
    have eqU := sum_eq_zero_iff_of_nonneg (s:=univ) (fun i _ => (cells i).2.1)
    dsimp only [F]; refine ⟨⟨(le_div_iff₀ pos).mpr (by linarith only [l,low]),
      (div_le_iff₀ pos).mpr (by linarith only [u,high])⟩,?_,?_⟩
    · rw [div_eq_iff pos.ne']; constructor
      · intro e i; exact (cells i).2.2.1.mp (eqL.mp (by linarith only [l,e]) i (mem_univ _))
      · intro all; have z := eqL.mpr fun i _ => (cells i).2.2.1.mpr (all i)
        linarith only [l,z]
    · rw [div_eq_iff pos.ne']; constructor
      · intro e i; exact (cells i).2.2.2.mp (eqU.mp (by linarith only [u,e]) i (mem_univ _))
      · intro all; have z := eqU.mpr fun i _ => (cells i).2.2.2.mpr (all i)
        linarith only [u,z]
  refine ⟨?_,both,?_⟩
  · intro b z k n pn bit slide
    constructor
    · intro changes
      have word t (ht : t<n) : z t=(k:ℤ)+b t ∧ b (t+2*k+1)=1-b t ∧
          z (t+1)=(k:ℤ)+1-b t := by
        have a := bit t; have c := bit (t+2*k+1); have s := slide t ht; have ch := changes t ht
        omega
      refine ⟨(word 0 pn).1,fun t ht => (word t ht).2.1,?_⟩
      intro t ht; have a := (word t (by omega)).2.2; have c := (word (t+1) ht).1; omega
    · rintro ⟨start,opp,alt⟩
      have count t (ht : t<n) : z t=(k:ℤ)+b t := by
        induction t with
        | zero => exact start
        | succ j ih => have a := slide j (by omega); have c := opp j (by omega)
                       have d := alt j ht; have e := ih (by omega); omega
      intro t ht; have a := slide t ht; have e := count t ht; have c := opp t ht; have d := bit t
      omega
  · intro a ⟨i,le⟩ ⟨j,lt⟩; have h := both a
    exact ⟨lt_of_le_of_ne h.1.1 (fun e => (not_lt_of_ge le) ((h.2.1.mp e.symm) i)),
      lt_of_le_of_ne h.1.2 (fun e => (not_le_of_gt lt) ((h.2.2.mp e) j))⟩

end MathlibExt.Probability
