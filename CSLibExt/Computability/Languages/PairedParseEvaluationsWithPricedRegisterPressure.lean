/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-! # Coupled register loads under opposite child orders -/

@[expose] public section
namespace ParsePressure

/-- **A priced parse has terminal storage bills and two prices at each binary fork.**
A full finite tree has an integer bill at each terminal for every natural incoming load.
At each ordered fork the two integer prices apply when the left child or the right child,
respectively, is visited first. One completed child occupies a cell during its sibling visit.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered children. The priced evaluation model is local. Defined here. -/
inductive Parse
  | tip (tariff : ℕ → ℤ)
  | fork (lr rl : ℤ) (left right : Parse)

/-- **One bit at every fork fixes a depth-first schedule and its opposite companion.**
On a fixed parse a true bit defers the left child in the first schedule. The companion
uses the opposite bit at every fork. Child orders can be chosen independently lower down.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary forks. The paired schedule description is local. Defined here. -/
def Menu : Parse → Type
  | .tip _ => Unit
  | .fork _ _ l r => Bool × Menu l × Menu r

/-- **A terminal address names an occurrence even when its bill is repeated.**
On a finite parse, a fork gives disjoint tags to the addresses in its two children.
A terminal has one address, independent of its chosen tariff.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tree positions. The address alphabet is local. Defined here. -/
def Site : Parse → Type
  | .tip _ => Unit
  | .fork _ _ l r => Site l ⊕ Site r

/-- **The load observed at a leaf includes exactly the retained earlier siblings.**
Start a given parse schedule with a natural number of occupied cells. At each fork only
the child visited second receives one extra occupied cell. Follow the specified leaf address.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies child order. The retained load reading is local. Defined here. -/
def load : (t : Parse) → Menu t → ℕ → Site t → ℕ
  | .tip _, _, x, _ => x
  | .fork _ _ _ _, (b,l,_), x, .inl p => load _ l (if b then x+1 else x) p
  | .fork _ _ _ _, (b,_,r), x, .inr p => load _ r (if b then x else x+1) p

/-- **The bill charges each visited leaf at its actual load and each fork once.**
For a fixed priced parse, a paired schedule and a natural incoming load, add each terminal's
specified bill at the first schedule's load and the price of the chosen child ordering.
The companion's additional retention is complementary along each path, so a charge for it
can be included in the leaf tariff when the total incoming load of the pair is fixed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse evaluation. The combined price is local. Defined here. -/
def bill : (t : Parse) → Menu t → ℕ → ℤ
  | .tip a, _, x => a x
  | .fork u _ _ _, (false,l,r), x => bill _ l x + bill _ r (x+1) + u
  | .fork _ v _ _, (true,l,r), x => bill _ l (x+1) + bill _ r x + v

/-- **Priced subtrees determine a minimum expenditure at each incoming load.**
For a finite priced parse and a natural load, compare the two permitted orders at a fork,
charging each child at the load it receives and adding the corresponding orientation fee.
A terminal pays its supplied integer tariff. Fees and tariffs need not be nonnegative.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary choices. The minimum bill function is local. Defined here. -/
def value : Parse → ℕ → ℤ
  | .tip f,x => f x
  | .fork u v l r,x => min (value l x+value r (x+1)+u) (value l (x+1)+value r x+v)

/-- **Discrete convexity is required only of the individual terminal tariffs.**
On a finite parse the change in each terminal bill on increasing its load by one must be
nondecreasing with the initial load. The prices of the two orientations are unrestricted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies terminal occurrences. The price condition is local. Defined here. -/
def regular : Parse → Prop
  | .tip f => Monotone (fun x => f (x+1)-f x)
  | .fork _ _ l r => regular l ∧ regular r

private def plan : (t : Parse) → ℕ → Menu t
  | .tip _,_ => ()
  | .fork u v l r,x =>
    if value l x+value r (x+1)+u ≤ value l (x+1)+value r x+v then
      (false,plan l x,plan r (x+1))
    else (true,plan l (x+1),plan r x)
private theorem attains (t : Parse) (x : ℕ) : bill t (plan t x) x = value t x := by
  induction t generalizing x with
  | tip => rfl
  | fork u v l r il ir =>
    simp only [plan]; split_ifs with h
    · simp only [h,↓reduceIte,bill,il,ir,value,min_eq_left h]
    · simp only [h,↓reduceIte,bill,il,ir,value,min_eq_right (le_of_not_ge h)]
private theorem least (t : Parse) (m : Menu t) (x : ℕ) : value t x ≤ bill t m x := by
  induction t generalizing x with
  | tip => exact le_rfl
  | fork u v l r il ir =>
    obtain ⟨b,p,q⟩ := m; cases b
    · exact (min_le_left ..).trans (add_le_add_left (add_le_add (il p x) (ir q (x+1))) _)
    · exact (min_le_right ..).trans (add_le_add_left (add_le_add (il p (x+1)) (ir q x)) _)
private theorem ordered (t : Parse) (p : Site t) : Monotone (fun x => load t (plan t x) x p) := by
  induction t with
  | tip => exact monotone_id
  | fork u v l r il ir =>
    intro x y le
    rcases eq_or_lt_of_le le with eq|lt
    · subst y; exact le_rfl
    · let c := fun k => value l k+value r (k+1)+u ≤ value l (k+1)+value r k+v
      cases p with
      | inl a =>
        by_cases hx : c x <;> by_cases hy : c y <;> dsimp only [c] at hx hy <;>
          simp only [plan,hx,hy,↓reduceIte,load,Bool.false_eq_true] <;> apply il a <;> omega
      | inr a =>
        by_cases hx : c x <;> by_cases hy : c y <;> dsimp only [c] at hx hy <;>
          simp only [plan,hx,hy,↓reduceIte,load,Bool.false_eq_true] <;> apply ir a <;> omega

/-- **One load-ordered family of schedules attains every minimum simultaneously.**
Given any finite priced parse, one can choose a minimizing paired schedule for every natural
incoming load. At each named leaf the actual first-schedule load is nondecreasing across
this entire family, even if an optimal fork must switch which child is deferred. The claimed
bill is no greater than that of any competing order at the same load. Convexity is not needed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse schedules. The common monotone realization is local. Proved here. -/
theorem coupled (t : Parse) : ∃ m : ℕ → Menu t,
    (∀ x, bill t (m x) x = value t x) ∧ (∀ x p, value t x ≤ bill t p x) ∧
      ∀ a, Monotone (fun x => load t (m x) x a) := ⟨plan t,attains t,fun x p => least t p x,
        ordered t⟩

private theorem delta (l r : ℕ → ℤ) (u v : ℤ) (x : ℕ) :
    min (l (x+1)+r (x+2)+u) (l (x+2)+r (x+1)+v) - min (l x+r (x+1)+u) (l (x+1)+r x+v) =
      max (l (x+1)-l x-u) (r (x+1)-r x-v) + min (r (x+2)-r (x+1)+u) (l (x+2)-l (x+1)+v) := by
  omega

/-- **The optimal total bill has nondecreasing unit-load increments.**
On a finite parse assume every leaf has nondecreasing integer marginal charges. The two
prices of a fork are constant in the incoming load and may be unequal. The globally minimal
bill then also has nondecreasing increments; convexity is retained without fixing which
orientation is optimal or assuming it switches only once.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies recursive parse structure. The optimal marginal law is local. Proved here. -/
theorem convexBill (t : Parse) (h : regular t) : Monotone (fun x => value t (x+1)-value t x) := by
  induction t with
  | tip => exact h
  | fork u v l r il ir =>
    intro x y le; dsimp only [value]
    rw [delta (value l) (value r) u v x,delta (value l) (value r) u v y]
    have a := il h.1 le; have b := ir h.2 le
    have c := ir h.2 (Nat.succ_le_succ le); have d := il h.1 (Nat.succ_le_succ le)
    exact add_le_add (max_le_max (sub_le_sub_right a _) (sub_le_sub_right b _))
      (min_le_min (add_le_add_left c _) (add_le_add_left d _))

end ParsePressure
