/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Packing clockwise evidence at two sampling lags

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, pp. 93–94. Vadhan discusses observations along graph walks. This optimization concerns a
deterministic tour observed at two speeds with a shared ternary readout.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.TernaryTwoSpeedArrowPacking
open Finset

/-- **Signed orientation recorded between two colors.**
In cyclic order on three colors, an advance by one scores $+1$, a retreat by one
scores $-1$, and observing the same color twice scores zero. This is an oriented
observation; its absolute value is not the score.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, pp. 93–94. Vadhan samples along walks. This signed observable is specific to the
three-color tour considered here. -/
def turn (a b : Fin 3) : ℤ := if a=b then 0 else if b=a+1 then 1 else -1

private theorem site : ∀ a b c : Fin 3,
    2*(turn a b+turn b c)+turn a c ≤ 3 ∧
    (2*(turn a b+turn b c)+turn a c=3 ↔ 0≤turn a b ∧ 0≤turn b c ∧ 0<turn a b+turn b c) := by decide

/-- **All prescribed holding phases of an optimal two-speed layout are characterized.**
On a tour of $5m$ slots with $m>0$, sum the signed observations at stride one and
at stride two. The greatest possible smaller sum is $3m$. For a prescribed subset
of phases there is an attaining periodic layout whose stride-one holds occur exactly
there if and only if it has $2m$ phases and no two are cyclically consecutive. In
particular, the same labeling works at both speeds; separate layouts do not count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, pp. 93–94. Vadhan discusses observations on a walk. The simultaneous placement and the
prescription of holding phases are proved here for deterministic tours. -/
theorem packing (m : ℕ) (pos : 0 < m) :
    let n := 5*m; let periodic := fun x : ℕ → Fin 3 ↦ ∀ i,x (i+n)=x i
    let net := fun (x : ℕ → Fin 3) k ↦ ∑ i∈range n,turn (x i) (x (i+k))
    let floorScore := fun x ↦ min (net x 1) (net x 2)
    IsGreatest {v : ℤ | ∃ x, periodic x ∧ floorScore x=v} (3*m) ∧
      ∀ S⊆range n, (∃ x,periodic x ∧ floorScore x=3*m ∧
        ∀ i<n,(i∈S ↔ x i=x (i+1))) ↔ S.card=2*m ∧ ∀ i∈S,(i+1)%n∉S := by
  classical
  intro n periodic net floorScore
  have pn : 0<n := by dsimp [n]; omega
  have budget (x : ℕ → Fin 3) (p : periodic x) :
      4*net x 1+net x 2≤3*n ∧ (4*net x 1+net x 2=3*n ↔
        ∀ i<n,let a := turn (x i) (x (i+1)); let b := turn (x (i+1)) (x (i+2));
          0≤a ∧ 0≤b ∧ 0<a+b) := by
    let d := fun i ↦ turn (x i) (x (i+1))
    have rot : (∑ i∈range n,d (i+1))=∑ i∈range n,d i := by
      have s := sum_range_succ' d n; rw [sum_range_succ] at s
      have E : d n=d 0 := by
        dsimp [d]; rw [←Nat.zero_add n,p]; simp only [Nat.zero_add] at *; rw [add_comm n 1,p]
      rw [E] at s; omega
    let f := fun i ↦ 2*(d i+d (i+1))+turn (x i) (x (i+2))
    have e i : f i≤3 := (site _ _ _).1
    have sum : (∑ i∈range n,f i)=4*net x 1+net x 2 := by
      simp only [f,sum_add_distrib,←mul_sum,sum_add_distrib,rot,net,d]; ring
    have cap := sum_le_sum (s:=range n) (fun i _ ↦ e i)
    have three : (∑ _i∈range n,(3:ℤ))=3*n := by simp; ring
    rw [sum,three] at cap; refine ⟨cap,?_⟩
    rw [←sum,←three,sum_eq_sum_iff_of_le (fun i _ ↦ e i)]
    simp only [mem_range]; exact forall_congr' (fun i ↦ imp_congr_right (fun _ ↦ (site _ _ _).2))
  have upper x (p : periodic x) : floorScore x≤3*m := by
    have h := (budget x p).1; have en : (n:ℤ)=5*m := by simp [n]
    change min _ _ ≤ _; omega
  have prescribe (S : Finset ℕ) (sub : S⊆range n) : (∃ x,periodic x ∧ floorScore x=3*m ∧
      ∀ i<n,(i∈S ↔ x i=x (i+1))) ↔ S.card=2*m ∧ ∀ i∈S,(i+1)%n∉S := by
    let step := fun i : ℕ ↦ if i%n∈S then (0:ℕ) else 1
    have total : (∑ i∈range n,step i)=n-S.card := by
      have term i (hi : i∈range n) : step i=(if i∈(range n)\S then 1 else 0) := by
        dsimp [step]; rw [Nat.mod_eq_of_lt (mem_range.mp hi)]; by_cases h : i∈S <;> simp [h,hi]
      rw [sum_congr rfl term]; have inc : (range n).filter (·∈range n\S)=range n\S := by ext; simp
      rw [sum_boole,inc,card_sdiff_of_subset sub,card_range]; rfl
    have periodicStep i : step (i+n)=step i := by simp [step]
    have edge (x : ℕ → Fin 3) (hp : periodic x)
        (valid : ∀ i<n,turn (x i) (x (i+1))=step i) (i : ℕ) (hn : i≤n) :
        turn (x i) (x (i+1))=step i := by
      rcases lt_or_eq_of_le hn with lt|rfl
      · exact valid _ lt
      · have zero := valid 0 pn; have A := hp 0; have B := hp 1; have C := periodicStep 0
        simp only [zero_add] at A C
        rw [add_comm 1 n] at B
        rw [A,B,C]; exact zero
    constructor
    · rintro ⟨x,hp,win,holds⟩
      have all := budget x hp; have en : (n:ℤ)=5*m := by simp [n]
      change min (net x 1) (net x 2)=3*(m:ℤ) at win
      have s : net x 1=3*m ∧ net x 2=3*m := by omega
      have tight := all.2.mp (by omega)
      have law i (hi : i<n) : turn (x i) (x (i+1))=step i := by
        have t := (tight i hi).1; have h := holds i hi
        dsimp only [step]; rw [Nat.mod_eq_of_lt hi]; by_cases z : i∈S
        · simp [z,h.mp z,turn]
        · have nz := mt h.mpr z; simp only [z,ite_false,Nat.cast_one]
          dsimp [turn] at t ⊢; split_ifs <;> omega
      have sz : (net x 1:ℤ)=(n-S.card:ℕ) := by
        dsimp only [net]
        rw [sum_congr rfl (fun i hi ↦ law i (mem_range.mp hi)),←Nat.cast_sum,total]
      have sc := card_le_card sub; rw [card_range] at sc
      refine ⟨by omega,?_⟩; intro i si nxt
      have hi := mem_range.mp (sub si); have a := law i hi; have b := edge x hp law (i+1) (by omega)
      have gt := (tight i hi).2.2
      have az : turn (x i) (x (i+1))=0 := by rw [a]; simp [step,Nat.mod_eq_of_lt hi,si]
      have bz : turn (x (i+1)) (x (i+2))=0 := by
        change turn (x (i+1)) (x ((i+1)+1))=0
        rw [b]; simp [step,nxt]
      rw [az,bz] at gt; omega
    · rintro ⟨sc,noPair⟩
      let count := fun i ↦ ∑ j∈range i,step j
      let lift := fun i : ℕ ↦ (⟨i%3,Nat.mod_lt _ (by decide)⟩ : Fin 3)
      let x := fun i ↦ lift (count i)
      have advance i : x (i+1)=x i+lift (step i) := by
        apply Fin.ext; dsimp only [x,count,lift]; rw [sum_range_succ,Fin.val_add]
        exact Nat.add_mod ..
      have closed : periodic x := by
        intro i; induction i with
        | zero => have g : count n=3*m := by dsimp only [count]; rw [total,sc]; dsimp [n]; omega
                  rw [zero_add]
                  change lift (count n)=lift (count 0)
                  rw [g]; apply Fin.ext; simp [lift,count]
        | succ i ih => rw [show i+1+n=(i+n)+1 by omega,advance,advance i,ih,periodicStep]
      have forward i : turn (x i) (x (i+1))=(step i:ℤ) := by
        rw [advance]; dsimp only [step]; split_ifs
        · exact (show ∀ a : Fin 3,turn a (a+0)=0 by decide) _
        · exact (show ∀ a : Fin 3,turn a (a+1)=1 by decide) _
      have net1 : net x 1=3*m := by dsimp [net]; simp_rw [forward,←Nat.cast_sum,total]; omega
      have yes := (budget x closed).2.mpr (by
        intro i hi; dsimp; rw [forward,show i+2=i+1+1 by omega,forward]; have mv := noPair i
        dsimp only [step]; rw [Nat.mod_eq_of_lt hi]; split_ifs <;> simp_all)
      have en : (n:ℤ)=5*m := by simp [n]
      refine ⟨x,closed,by change min _ _=_; omega,?_⟩
      intro i hi; rw [advance]; dsimp only [step]; rw [Nat.mod_eq_of_lt hi]
      by_cases q : i∈S
      · simpa only [q,ite_true,true_iff,show lift 0=0 from rfl] using (show x i=x i+0 by omega)
      · simpa only [q,ite_false,false_iff,show lift 1=1 from rfl] using (show x i≠x i+1 by omega)
  refine ⟨⟨?_,?_⟩,prescribe⟩
  · let S := (range (2*m)).image (fun j ↦ 2*j)
    have sub : S⊆range n := by
      intro i hi; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have l := mem_range.mp hj; apply mem_range.mpr; dsimp [n]; omega
    have inj : Function.Injective (fun j : ℕ ↦ 2*j) := by intro j k e; change 2*j=2*k at e; omega
    have count : S.card=2*m := by dsimp only [S]; rw [card_image_of_injective _ inj,card_range]
    have isolated : ∀ i∈S,(i+1)%n∉S := by
      intro i hi bad; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi; obtain ⟨k,_,eq⟩ := mem_image.mp bad
      have l := mem_range.mp hj
      rw [Nat.mod_eq_of_lt (show 2*j+1<n by dsimp [n]; omega)] at eq
      change 2*k=2*j+1 at eq; omega
    obtain ⟨x,hp,hx,_⟩ := (prescribe S sub).mpr ⟨count,isolated⟩; exact ⟨x,hp,hx⟩
  · rintro v ⟨x,hp,rfl⟩; exact upper _ hp

end MathlibExt.Combinatorics.TernaryTwoSpeedArrowPacking
