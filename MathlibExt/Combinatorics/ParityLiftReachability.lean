/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Reachability in parity-labelled graph lifts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.1–2.4.2, Computational Problem 2.40 and Definition 2.48, pp. 32–35. Vadhan poses graph
reachability and describes walks on directed multigraphs. The two-sheet lift, closed-walk
obstruction and potential criterion are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ParityLiftReachability
variable {V : Type*}

/-- **Walk with accumulated sheet change.** An edge carries an element of the field with
two elements. Extend a walk by adding the last edge label. Thus from sheet $a$ a walk with
accumulated change $k$ ends on sheet $a+k$. Parallel edges with different labels are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.1–2.4.2, Computational Problem 2.40 and Definition 2.48, pp. 32–35. The source treats walks
in directed multigraphs. This sheet-labelled reachability relation is defined here. -/
inductive Walk (E : V → V → ZMod 2 → Prop) : V → V → ZMod 2 → Prop
  | stay (v : V) : Walk E v v 0
  | step {x y z : V} {p q : ZMod 2} : Walk E x y p → E y z q → Walk E x z (p+q)

private theorem join {E : V → V → ZMod 2 → Prop} {x y z : V} {a b : ZMod 2}
    (h : Walk E x y a) (g : Walk E y z b) : Walk E x z (a+b) := by
  induction g with
  | stay => simpa using h
  | step pre edge ih => simpa [add_assoc] using Walk.step ih edge

private theorem back {E : V → V → ZMod 2 → Prop} (rev : ∀ x y k, E x y k → E y x k)
    {x y : V} {a : ZMod 2} (w : Walk E x y a) : Walk E y x (-a) := by
  have neg : ∀ k : ZMod 2, -k=k := by decide +kernel
  induction w with
  | stay => simpa using Walk.stay (E := E) _
  | @step y z p q pre edge ih =>
    have one : Walk E z y q := by simpa using Walk.step (Walk.stay z) (rev y z q edge)
    simpa [neg,add_comm] using join one ih

/-- **A potential certifies the parity of every walk.** If edge labels equal differences of
a vertex potential valued in the two-element field, every walk's sheet change equals the
potential difference of its endpoints. In particular no closed walk can flip the sheet.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.1–2.4.2, Computational Problem 2.40 and Definition 2.48, pp. 32–35. The source asks whether
two base vertices communicate. The sheet invariant for a labelled walk is derived here. -/
theorem invariant {E : V → V → ZMod 2 → Prop} (f : V → ZMod 2)
    (edge : ∀ x y k, E x y k → k = f y - f x) {x y : V} {p : ZMod 2} (w : Walk E x y p) :
    p = f y - f x := by
  induction w with
  | stay => simp
  | step pre e ih => rw [ih,edge _ _ _ e]; abel

/-- **The two-component alternative.** Suppose every labelled edge can be reversed with the
same label, and every base vertex is reachable from a fixed root. There is no odd closed walk
at the root exactly when a vertex potential describes every edge label. In that case the
potential can be chosen so that a walk between any two vertices exists exactly for its
predicted sheet change. The two lifted components are the level sets of sheet minus potential.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.1–2.4.2, Computational Problem 2.40 and Definition 2.48, pp. 32–35. The source's ordinary
reachability problem has no parity labels. The potential construction and classification of
reachable sheets are derived here. -/
theorem split (E : V → V → ZMod 2 → Prop) (rev : ∀ x y k, E x y k → E y x k) (o : V)
    (conn : ∀ x, ∃ p, Walk E o x p) :
    (¬Walk E o o 1) ↔ ∃ f : V → ZMod 2, (∀ x y k, E x y k → k = f y - f x) ∧
      ∀ x y k, Walk E x y k ↔ k=f y - f x := by
  classical
  constructor
  · intro no; choose f path using conn
    have unique (x : V) (k : ZMod 2) (h : Walk E o x k) : k=f x := by
      have loop := join h (back rev (path x))
      have alt : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide +kernel
      rcases alt (k+ -f x) with eq|eq
      · exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using eq)
      · exact False.elim (no (eq ▸ loop))
    have lab x y k (e : E x y k) : k=f y - f x := by
      have h := unique y _ (Walk.step (path x) e); linear_combination h
    refine ⟨f,lab,fun x y k ↦ ⟨invariant f lab,?_⟩⟩
    rintro rfl; simpa [sub_eq_add_neg,add_comm] using join (back rev (path x)) (path y)
  · rintro ⟨f,lab,_⟩ odd; have eq := invariant f lab odd; simp at eq

/-- **An odd closed walk connects the whole lift.** Under the same reversible connected
base hypotheses, every sheet change is reachable between every pair of vertices precisely
when some closed walk at the chosen root has odd label. Insert that loop, when necessary,
between a return to the root and a walk out to the destination. No finiteness is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.1–2.4.2, Computational Problem 2.40 and Definition 2.48, pp. 32–35. This constructive parity
obstruction is local; it is not a complexity or time bound for undirected connectivity. -/
theorem connected (E : V → V → ZMod 2 → Prop) (rev : ∀ x y k, E x y k → E y x k) (o : V)
    (conn : ∀ x, ∃ p, Walk E o x p) :
    (∀ x y k, Walk E x y k) ↔ Walk E o o 1 := by
  refine ⟨fun h ↦ h o o 1,?_⟩; intro odd x y k
  obtain ⟨a,ax⟩ := conn x; obtain ⟨b,by'⟩ := conn y
  have w := back rev ax; have v := join w by'; have z := join (join w odd) by'
  have alt : ∀ a b k : ZMod 2, k= -a+b ∨ k=(-a+1)+b := by decide +kernel
  exact (alt a b k).elim (fun e ↦ e ▸ v) (fun e ↦ e ▸ z)

end MathlibExt.Combinatorics.ParityLiftReachability
