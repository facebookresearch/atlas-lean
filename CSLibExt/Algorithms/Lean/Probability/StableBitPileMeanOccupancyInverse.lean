/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Mean tag positions after stable binary collection -/

@[expose] public section
namespace PileMean
open Finset

/-- **Collect low tags before high tags, preserving the order inside each pile.**
Each named tag independently chooses low with its own probability. An earlier tag
stays ahead unless it is high while the observed tag is low. A later tag passes the
observed tag exactly when it is low and the observed tag is high. Summing these
pair probabilities gives the expected zero-based rank.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book provides finite random trials.
The stable rank observation is local. Defined here. -/
def mean {n : Nat} (p : Fin n → ℚ) (i : Fin n) :=
  (∑ j ∈ univ.filter (fun j => j < i),(1-p i*(1-p j)))+
    ∑ j ∈ univ.filter (fun j => i < j),p j*(1-p i)

/-- **Pairwise independence suffices for the stable output-rank expectation.**
Each random outcome assigns a bit to every tag; the weights sum to one.
For distinct tags the chance that one is low and the other high is the product of
its two marginal chances. No higher-order independence is needed for this readout.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies random choices. The
stable-order expectation is local. Proved here. -/
theorem expectation {n : Nat} {Ω : Type*} [Fintype Ω] (P : Ω → ℚ) (unit : ∑ o, P o = 1)
    (x : Ω → Fin n → Bool) (p : Fin n → ℚ)
    (pairs : ∀ a b, a ≠ b → (∑ o, P o * (if x o a && !x o b then 1 else 0)) = p a * (1 - p b))
    (i : Fin n) :
    let crosses := fun o a b => if x o a && !x o b then (1 : ℚ) else 0
    let rank := fun o => (∑ j ∈ univ.filter (fun j => j < i),(1-crosses o i j))+
      ∑ j ∈ univ.filter (fun j => i < j),crosses o j i
    (∑ o,P o*rank o)=mean p i := by
  intro crosses rank; dsimp only [rank,mean]; simp_rw [mul_add,mul_sum]; rw [sum_add_distrib]
  congr 1
  · rw [sum_comm]; apply sum_congr rfl; intro j m
    simp_rw [mul_sub,mul_one]; rw [sum_sub_distrib,unit,pairs i j (mem_filter.mp m).2.ne']; ring
  · rw [sum_comm]; apply sum_congr rfl; intro j m; exact pairs j i (mem_filter.mp m).2.ne'

/-- **One stable collection identifies every label rate from tag means and mean low-pile size.**
The input order and the names are fixed. No joint output, reverse-order experiment,
or individual labels are observed. The two deterministic extremes have identical
rank observations despite different pile sizes whenever at least one tag exists.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives independent random
steps. The one-order rank inverse is local. Proved here. -/
theorem identify {n : Nat} (p q : Fin n → ℚ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (size : ∑ i, p i = ∑ i, q i) :
    ((∀ i,mean p i=mean q i) ↔ p=q) ∧
      ∀ i : Fin n,mean (fun _ => 0) i=mean (fun _ => 1) i := by
  classical
  let L := fun i : Fin n => univ.filter (fun j => j < i)
  let R := fun i : Fin n => univ.filter (fun j => i < j)
  let pre := fun (f : Fin n → ℚ) i => ∑ j ∈ L i,f j
  let post := fun (f : Fin n → ℚ) i => ∑ j ∈ R i,f j
  have cut (f : Fin n → ℚ) i : pre f i+f i+post f i=∑ j,f j := by
    dsimp [pre,post,L,R]; rw [sum_filter,sum_filter]
    have one : f i=∑ j : Fin n,if j=i then f j else 0 := by simp
    conv_lhs => lhs; rhs; rw [one]
    rw [←sum_add_distrib,←sum_add_distrib]; apply sum_congr rfl; intro j _
    rcases lt_trichotomy j i with h|h|h
    · simp [h,h.ne,h.asymm]
    · simp [h]
    · simp [h,h.ne',h.asymm]
  have form (f : Fin n → ℚ) i : mean f i=(L i).card-f i*((L i).card-pre f i)+(1-f i)*post f i := by
    dsimp [mean,L,R,pre,post]; rw [sum_sub_distrib,←mul_sum,sum_sub_distrib,←sum_mul]
    simp [mul_comm]
  have shrink (x y : Fin n → ℚ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
      (sz : ∑ j,x j=∑ j,y j) i (prior : pre x i=pre y i) (obs : mean x i=mean y i) : ¬ x i<y i := by
    intro lt
    have eq := cut x i; have eq' := cut y i; rw [sz,prior] at eq
    have rest : post x i=post y i+(y i-x i) := by linarith
    have right : 0≤post y i := sum_nonneg (fun j _ => (hy j).1)
    have left : pre y i≤(L i).card := by
      calc _ ≤ ∑ _j ∈ L i,(1:ℚ) := sum_le_sum (fun j _ => (hy j).2)
           _ = _ := by simp
    rw [form,form,prior,rest] at obs
    have gap : 0<(y i-x i)*((L i).card-pre y i+post y i+(1-x i)) :=
      mul_pos (sub_pos.mpr lt) (by have := (hy i).2; linarith)
    nlinarith
  refine ⟨⟨?_,fun h i => by rw [h]⟩,fun i => by simp [mean]⟩
  intro obs; funext i; apply (wellFounded_lt.induction i); intro i ih
  have pr : pre p i=pre q i := sum_congr rfl (fun j m => ih j (mem_filter.mp m).2)
  exact le_antisymm (le_of_not_gt (shrink q p hp size.symm i pr.symm (obs i).symm))
      (le_of_not_gt (shrink p q hq size i pr (obs i)))

end PileMean
