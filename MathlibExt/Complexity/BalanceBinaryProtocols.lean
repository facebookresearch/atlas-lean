/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol

private def size {X Y : Type*} : Protocol X Y → ℕ
  | .output _ => 1
  | .alice _ l r | .bob _ l r => size l + size r
private lemma positive {X Y} (p : Protocol X Y) : 0 < size p := by
  induction p <;> simp_all [size]
private lemma pref (l r : Finset (List Bool)) :
    (l.map ⟨List.cons false,List.cons_injective⟩ ∪
      r.map ⟨List.cons true,List.cons_injective⟩).card =
      l.card + r.card := by
  rw [card_union_of_disjoint]; · simp
  apply disjoint_left.mpr; rintro _ h h'
  obtain ⟨a,_,rfl⟩ := mem_map.mp h; obtain ⟨b,_,eq⟩ := mem_map.mp h'
  exact Bool.noConfusion (List.cons.inj eq).1
private lemma count {X Y} (p : Protocol X Y) : p.leaves.card = size p := by
  induction p <;> simp_all [leaves,size,pref]

private abbrev Gate (X Y : Type*) := (X → Bool) ⊕ (Y → Bool)
private def fork {X Y} (g : Gate X Y) (yes no : Protocol X Y) := match g with
  | .inl a => Protocol.alice a no yes
  | .inr b => Protocol.bob b no yes
private def leftBit {X Y} : Gate X Y → X → Bool
  | .inl a => a | .inr _ => fun _ => true
private def rightBit {X Y} : Gate X Y → Y → Bool
  | .inl _ => fun _ => true | .inr b => b
private def invert {X Y} : Gate X Y → Gate X Y
  | .inl a => .inl (fun x => !(a x)) | .inr b => .inr (fun y => !(b y))
private lemma runFork {X Y} (g : Gate X Y) (p q : Protocol X Y) (x y) :
    (fork g p q).eval x y = if leftBit g x && rightBit g y then p.eval x y else q.eval x y := by
  cases g <;> simp [fork,eval,leftBit,rightBit]
private lemma sizeFork {X Y} (g : Gate X Y) (p q : Protocol X Y) :
    size (fork g p q) = size p + size q := by cases g <;> simp [fork,size,add_comm]

private def Cut {X Y} (N : ℕ) (p : Protocol X Y) :=
  ∃ (s t : Protocol X Y) (a : X → Bool) (b : Y → Bool), size s + size t = size p ∧
    N ≤ 3 * size s ∧ 3 * size s ≤ 2 * N ∧
    ∀ x y, p.eval x y = if a x && b y then s.eval x y else t.eval x y
private lemma step {X Y} (N : ℕ) (g : Gate X Y) (p q : Protocol X Y)
    (big : size q ≤ size p) (over : 2 * N < 3 * (size p + size q))
    (rec : 2 * N < 3 * size p → Cut N p) : Cut N (fork g p q) := by
  by_cases small : 3 * size p ≤ 2 * N
  · exact ⟨p,q,leftBit g,rightBit g,(sizeFork ..).symm,by omega,small,runFork g p q⟩
  · obtain ⟨s,t,a,b,num,lo,hi,run⟩ := rec (lt_of_not_ge small)
    refine ⟨s,fork g t q,fun x => leftBit g x && a x,fun y => rightBit g y && b y,?_,lo,hi,?_⟩
    · rw [sizeFork,sizeFork]; omega
    · intro x y; rw [runFork,runFork,run]
      dsimp only
      by_cases h₁ : leftBit g x <;> by_cases h₂ : rightBit g y <;>
        by_cases h₃ : a x <;> by_cases h₄ : b y <;> simp_all
private lemma cut {X Y} (N : ℕ) (base : 2 ≤ N) (p : Protocol X Y) :
    2 * N < 3 * size p → Cut N p := by
  have node (g : Gate X Y) (r l : Protocol X Y) (hr : 2 * N < 3 * size r → Cut N r)
      (hl : 2 * N < 3 * size l → Cut N l)
      (over : 2 * N < 3 * size (fork g r l)) : Cut N (fork g r l) := by
    rw [sizeFork] at over
    by_cases h : size l ≤ size r
    · exact step N g r l h over hr
    · obtain ⟨s,t,a,b,num,lo,hi,run⟩ := step N (invert g) l r (by omega) (by omega) hl
      refine ⟨s,t,a,b,?_,lo,hi,?_⟩
      · rw [sizeFork] at num ⊢; omega
      · intro x y; rw [← run,runFork,runFork]; cases g with
        | inl v => cases h : v x <;> simp [invert,leftBit,rightBit,h]
        | inr v => cases h : v y <;> simp [invert,leftBit,rightBit,h]
  induction p with
  | output b => simp [size]; omega
  | alice a l r hl hr => exact node (.inl a) r l hr hl
  | bob b l r hl hr => exact node (.inr b) r l hr hl

/-- **Logarithmic-depth protocol rebalancing.** A deterministic binary protocol with $L$ leaves
can be replaced by one with the same Boolean output on every input pair and depth at most
$2\log_{3 / 2} L$. The conclusion concerns output preservation, not preservation of transcripts.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644).
S. Lovett, [*Communication is bounded by root of rank*](https://arxiv.org/abs/1306.1877v2),
October 2013, §4.1, p. 7, invokes balancing to obtain communication logarithmic in the number
of leaves. The explicit depth constant, logarithm base and output-preserving construction are
proved here. -/
theorem balanced_protocol {X Y : Type*} (p : Protocol X Y) : ∃ q : Protocol X Y,
    q.eval = p.eval ∧ (q.depth : ℝ) ≤ 2 * Real.logb (3 / 2) p.leaves.card := by
  rw [count]
  have go (N : ℕ) : ∀ p : Protocol X Y, size p = N → ∃ q : Protocol X Y,
      q.eval = p.eval ∧ (q.depth : ℝ) ≤ 2 * Real.logb (3 / 2) N := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro p num
      by_cases base : 2 ≤ N
      · obtain ⟨s,t,a,b,sum,lo,hi,sem⟩ := cut N base p (by omega)
        obtain ⟨u,eu,du⟩ := ih (size s) (by omega) s rfl
        obtain ⟨v,ev,dv⟩ := ih (size t) (by omega) t rfl
        let q := Protocol.alice a v (Protocol.bob b v u)
        refine ⟨q,funext fun x => funext fun y => ?_,?_⟩
        · rw [sem]; cases ha : a x <;> cases hb : b y <;> simp [q,eval,eu,ev,ha,hb]
        · have shrink (d m : ℕ) (hm : 0 < m) (small : 3 * m ≤ 2 * N)
              (h : (d : ℝ) ≤ 2 * Real.logb (3 / 2) m) : (d : ℝ) + 2 ≤ 2 * Real.logb (3 / 2) N := by
            have le : (3 / 2 : ℝ) * m ≤ N := by
              have hreal : 3 * (m : ℝ) ≤ 2 * N := by exact_mod_cast small
              linarith
            have mono := Real.logb_le_logb_of_le (b := (3 / 2 : ℝ)) (by norm_num) (by positivity) le
            rw [Real.logb_mul (by norm_num) (by positivity),
              Real.logb_self_eq_one (by norm_num)] at mono
            linarith
          have bu := shrink _ _ (positive s) hi du
          have bv := shrink _ _ (positive t) (by omega) dv
          let R := 2 * Real.logb (3 / 2) N
          have inner : max (v.depth : ℝ) u.depth ≤ R - 2 :=
            max_le (by dsimp [R]; linarith) (by dsimp [R]; linarith)
          have outer : max (v.depth : ℝ) (max (v.depth : ℝ) u.depth + 1) ≤ R - 1 :=
            max_le (by dsimp [R]; linarith) (by linarith)
          simp only [q,depth,Nat.cast_add,Nat.cast_max,Nat.cast_one]
          change _ ≤ R; linarith
      · have z := positive p
        have one : size p = 1 := by omega
        cases p with
        | output b => exact ⟨.output b,rfl, by simp [depth,show N = 1 by omega]⟩
        | alice a l r | bob a l r =>
          simp only [size] at one; have := positive l; have := positive r; omega
  exact go _ p rfl

end MathlibExt.Computability.CommunicationComplexity
