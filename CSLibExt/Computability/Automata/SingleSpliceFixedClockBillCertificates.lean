/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! # Fixed-horizon bills from a reversible ordinary route and exceptional transitions -/

@[expose] public section
namespace SpliceClock

/-- **A clocked run pays for the state occupied before each tick.**
The bill of a finite prefix is the sum of the signed integer charges of its
states, in their given order. No charge is paid at the terminal clock tick.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
state runs. The signed fixed-horizon meter is local. Defined here. -/
def bill {Q : Type*} (d : Q → ℤ) (r : Nat → Q) : Nat → ℤ
  | 0 => 0
  | k+1 => d (r 0) + bill d (fun t => r (t+1)) k

/-- **The ordinary clock meter follows one prescribed transition at each tick.**
It charges for the start and its subsequent states strictly before the natural
deadline, with an empty sum at zero. The charges may be signed differences
between two proposed meters.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
deterministic moves. The ordinary clock experiment is local. Defined here. -/
def ordinary {Q : Type*} (p : Q → Q) (d : Q → ℤ) : Nat → Q → ℤ
  | 0,_ => 0
  | k+1,x => d x + ordinary p d k (p x)

private theorem append {Q : Type*} (p : Q → Q) (d : Q → ℤ) (a b : Nat) (x : Q) :
    ordinary p d (a+b) x = ordinary p d a x + ordinary p d b (p^[a] x) := by
  induction a generalizing x with
  | zero => simp [ordinary]
  | succ a ih => rw [Nat.succ_add]; simp only [ordinary,Function.iterate_succ_apply,ih]; ring

/-- **Every fixed-clock comparison is decided by runs with at most one splice.**
The legal transition relation contains every step of an ordinary permutation.
The horizon is a fixed positive number of ticks. A state can start any test;
the finite or infinite size of the state space is irrelevant. Two meters have
identical bills on all legal runs exactly when their signed difference vanishes
on every ordinary run and every run that takes one allowed alternative step
between two ordinary segments. A suffix of length zero is allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies transition rows. The single-splice certificate is local. Proved here. -/
theorem certify {Q : Type*} (p : Equiv.Perm Q) (E : Q → Q → Prop) (legal : ∀ x, E x (p x))
    (n : Nat) (pos : 0 < n) (d : Q → ℤ) :
    (∀ r : Nat → Q, (∀ i, i+1 < n → E (r i) (r (i+1))) → bill d r n = 0) ↔
      (∀ x, ordinary p d n x = 0) ∧ ∀ x y a k, a+1+k=n → E (p^[a] x) y →
        ordinary p d (a+1) x + ordinary p d k y = 0 := by
  have canonical x t : bill d (fun i => p^[i] x) t=ordinary p d t x := by
    induction t generalizing x with
    | zero => rfl
    | succ t ih =>
      simpa only [bill,ordinary,Function.iterate_zero_apply,Function.iterate_succ_apply]
        using congrArg (d x + ·) (ih (p x))
  let cut := fun (a : Nat) (x y : Q) (i : Nat) => if i<a+1 then p^[i] x else p^[i-(a+1)] y
  have pieces a k x y : bill d (cut a x y) (a+1+k)=ordinary p d (a+1) x+ordinary p d k y := by
    induction a generalizing x with
    | zero =>
      rw [show 0+1+k=k+1 by omega,bill]; dsimp [cut]; simp [ordinary,canonical]
    | succ a ih =>
      rw [show a.succ+1+k=(a+1+k)+1 by omega,bill,ordinary]
      have shifted : (fun i => cut (a+1) x y (i+1))=cut a (p x) y := by
        funext i; dsimp [cut]
        by_cases h : i<a+1
        · simp only [h,show i+1<a+1+1 by omega,ite_true]
        · simp only [h,show ¬i+1<a+1+1 by omega,ite_false]
          rw [show i+1-(a+1+1)=i-(a+1) by omega]
      rw [shifted,ih]; simp [cut,add_assoc]
  constructor
  · intro all; constructor
    · intro x; rw [←canonical]
      exact all _ (fun i _ => by rw [Function.iterate_succ_apply']; apply legal)
    · intro x y a k eq edge; rw [←pieces,eq]; apply all; intro i _
      simp only [cut]; split_ifs with h b b
      · rw [Function.iterate_succ_apply']; exact legal _
      · have e : i=a := by omega
        subst i; simpa using edge
      · omega
      · rw [show i+1-(a+1)=(i-(a+1))+1 by omega,Function.iterate_succ_apply']; exact legal _
  · rintro ⟨zero,single⟩
    have branch k (cap : k<n) u v (edge : E u v) : ordinary p d k (p u)=ordinary p d k v := by
      let a:=n-1-k; obtain ⟨x,hx⟩:=p.surjective.iterate a u
      have eq : a+1+k=n := by dsimp [a]; omega
      have one:=single x v a k eq (hx ▸ edge); have two:=zero x
      rw [←eq,append,Function.iterate_succ_apply',hx] at two; omega
    have arbitrary k (cap : k≤n) (r : Nat → Q) (ok : ∀ i, i+1<k → E (r i) (r (i+1))) :
        bill d r k=ordinary p d k (r 0) := by
      induction k generalizing r with
      | zero => rfl
      | succ k ih =>
        rw [bill,ordinary,ih (by omega) _ (fun i l => ok (i+1) (by omega))]
        by_cases empty : k=0; · subst k; rfl
        rw [branch k (by omega) (r 0) (r 1) (ok 0 (by omega))]
    intro r ok; obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [arbitrary _ le_rfl _ ok,zero]

/-- **Different splice positions can carry arbitrary independent signed discrepancies.**
Take two disjoint ordinary cycles with the same positive period. Give the first
cycle zero charges and let the sole exceptional move jump from its phase zero
to phase zero of the second. For any prescribed integer discrepancy on phases,
zero at phase zero, there is a state meter with zero bill on every unspliced
full period and exactly the prescribed discrepancy after each splice, indexed
by the number of remaining ticks. Thus checking other positions need not
detect a discrepancy confined to a single nonzero suffix length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
cyclic paths. The arbitrary single-splice response is local. Proved here. -/
theorem prescribe (n : Nat) (F : ZMod (n + 1) → ℤ) (origin : F 0 = 0) :
    let p := fun s : Bool × ZMod (n + 1) => (s.1,s.2+1)
    ∃ d : Bool × ZMod (n + 1) → ℤ, (∀ s, ordinary p d (n+1) s=0) ∧
      ∀ x : ZMod (n + 1), ∀ a k : Nat, x+a=0 → a+1+k=n+1 →
        ordinary p d (a+1) (false,x)+ordinary p d k (true,0)=F k := by
  intro p; let d:=fun s : Bool × ZMod (n + 1) => if s.1 then F (s.2+1)-F s.2 else 0
  have read k b (x : ZMod (n + 1)) : ordinary p d k (b,x)=if b then F (x+k)-F x else 0 := by
    induction k generalizing x with
    | zero => simp [ordinary]
    | succ k ih => cases b <;> simp [ordinary,p,d,ih,Nat.cast_succ,add_comm,add_left_comm]
  refine ⟨d,?_,?_⟩
  · rintro ⟨b,x⟩; rw [read]; simp
  · intro x a k _ _; simp [read,origin]

end SpliceClock
