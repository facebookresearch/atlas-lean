/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Cyclic stride discrepancy and the cost of making each residue lane constant -/

@[expose] public section
namespace StrideRepair
open Finset

/-- **A cyclic stride shift compares two positions in each residue lane.**
Index a length-$bm$ text by a lane and a cyclic coordinate of length $m$. Advancing that
coordinate by one represents moving by the stride, without moving between lanes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word positions, pp. 6–7; Lecture 4, Exercise 6(i), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
word positions and cyclic shifts. Defined here. -/
def miss {B A : Type*} [Fintype B] [DecidableEq A] {m : Nat} (w : B → Fin m → A)
    (j : Fin m) := ∑ b : B,(univ.filter (fun i => w b i≠w b (i+j))).card

/-- **The repair bill counts substitutions to a word constant on each lane.**
Each lane may choose its own replacement letter.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word positions, pp. 6–7; Lecture 4, Exercise 6(i), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the position model. Defined here. -/
def bill {B A : Type*} [Fintype B] [DecidableEq A] {m : Nat} (w : B → Fin m → A) (c : B → A) :=
  ∑ b : B,(univ.filter (fun i => w b i≠c b)).card

/-- **The full stride-shift census controls the least possible periodic repair in both directions.**
If $E$ is the minimum number of substitutions and $T$ the sum of Hamming disagreements
over the $m$ shifts, then $mE≤T≤2mE$. More exactly, within each lane the total is $m^2$
minus the sum of the squared letter frequencies. A most frequent letter attains the
repair minimum independently in every lane. The shift total vanishes precisely for an
already lane-constant word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word positions, pp. 6–7; Lecture 4, Exercise 6(i), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the cyclic shift and word positions. Proved here. -/
theorem compare {B A : Type*} [Fintype B] [Fintype A] [DecidableEq A] {m : Nat} [NeZero m]
    (w : B → Fin m → A) :
    let freq := fun b a => (univ.filter (fun i => w b i=a)).card
    let T := ∑ j,miss w j
    ∃ c : B → A,(∀ b a,freq b a≤freq b (c b)) ∧ IsLeast (Set.range (bill w)) (bill w c) ∧
      T+(∑ b,∑ a,(freq b a)^2)=Fintype.card B*m^2 ∧
      m*bill w c≤T ∧ T≤2*m*bill w c ∧ (T=0 ↔ ∀ b i,w b i=c b) := by
  classical
  intro f T
  have peak (b : B) : ∃ a,∀ z,f b z≤f b a := by
    obtain ⟨a,_,h⟩ := exists_max_image univ (f b) ⟨w b 0,mem_univ _⟩
    exact ⟨a,fun z => h z (mem_univ _)⟩
  choose c max using peak
  let absent (b : B) (a : A) := (univ.filter (fun i => w b i≠a)).card
  have split (b : B) (a : A) : absent b a+f b a=m := by
    have h := card_filter_add_card_filter_not (s:=(univ : Finset (Fin m))) (fun i => w b i=a)
    simpa only [absent,f,add_comm,card_univ,Fintype.card_fin] using h
  have mass (b : B) : ∑ a,f b a=m := by
    simpa [f] using
      sum_card_fiberwise_eq_card_filter (univ : Finset (Fin m)) (univ : Finset A) (w b)
  have per (b : B) : (∑ j : Fin m,(univ.filter (fun i => w b i≠w b (i+j))).card)=
      ∑ a,f b a*absent b a := by
    calc
      _ = ∑ j : Fin m,∑ i : Fin m,if w b i≠w b (i+j) then 1 else 0 := by
        simp only [sum_boole,Nat.cast_id]
      _ = ∑ i : Fin m,absent b (w b i) := by
        rw [sum_comm]; apply sum_congr rfl; intro i _
        have h := Equiv.sum_comp (Equiv.addLeft i) (fun j => if w b j≠w b i then 1 else (0:Nat))
        change _=(univ.filter (fun j => w b j≠w b i)).card
        calc
          _ = ∑ j : Fin m,if w b (i+j)≠w b i then 1 else 0 := by
            apply sum_congr rfl; intro j _; by_cases e : w b i=w b (i+j)
            · simp [e]
            · simp [e,Ne.symm e]
          _ = ∑ j : Fin m,if w b j≠w b i then 1 else 0 := h
          _ = _ := sum_boole ..
      _ = _ := by
        rw [←sum_fiberwise univ (w b) (fun i => absent b (w b i))]; apply sum_congr rfl; intro a _
        calc _ = ∑ i ∈ univ.filter (fun i => w b i=a),absent b a := by
               apply sum_congr rfl; intro i h; rw [(mem_filter.mp h).2]
             _ = _ := by simp [f]
  have fix (b : B) : (∑ a,f b a*absent b a)+(∑ a,(f b a)^2)=m^2 := by
    rw [←sum_add_distrib]; calc
      _ = ∑ a,f b a*m := by apply sum_congr rfl; intro a _; have := split b a; nlinarith
      _ = _ := by rw [←sum_mul,mass,pow_two]
  have low (b : B) : m*absent b (c b)≤∑ a,f b a*absent b a := by
    rw [←mass b,sum_mul]; apply sum_le_sum; intro a _; apply Nat.mul_le_mul_left
    have := split b a; have := split b (c b); have := max b a; omega
  have high (b : B) : (∑ a,f b a*absent b a)≤2*m*absent b (c b) := by
    have eq := fix b
    have one := single_le_sum (fun a (_ : a ∈ (univ : Finset A)) => Nat.zero_le ((f b a)^2))
      (mem_univ (c b)); have s := split b (c b); nlinarith [sq_nonneg (absent b (c b) : Int)]
  have total : T=∑ b,∑ a,f b a*absent b a := by
    dsimp [T,miss]; rw [sum_comm]; exact sum_congr rfl (fun b _ => per b)
  have billEq (v : B → A) : bill w v=∑ b,absent b (v b) := rfl
  refine ⟨c,max,⟨⟨c,rfl⟩,?_⟩,?_,?_,?_,?_⟩
  · rintro _ ⟨v,rfl⟩; simp only [billEq]; apply sum_le_sum; intro b _
    have := max b (v b); have := split b (v b); have := split b (c b); omega
  · rw [total,←sum_add_distrib]; simp [fix]
  · rw [total,billEq,mul_sum]; exact sum_le_sum (fun b _ => low b)
  · rw [total,billEq,mul_sum]; exact sum_le_sum (fun b _ => high b)
  · constructor
    · intro z; have lo := sum_le_sum (s:=(univ : Finset B)) (fun b _ => low b)
      rw [←total,←mul_sum,z] at lo; have mp := NeZero.pos m
      have sum0 : (∑ b,absent b (c b))=0 :=
        (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero lo)).resolve_left (NeZero.ne m)
      intro b i; have h := (sum_eq_zero_iff.mp sum0) b (mem_univ _)
      by_contra ne; have pos : 0<absent b (c b) := card_pos.mpr ⟨i,by simp [ne]⟩; omega
    · intro ok; simp [T,miss,ok]

end StrideRepair
