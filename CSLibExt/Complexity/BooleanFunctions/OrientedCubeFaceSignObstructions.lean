/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Coordinate switches for nonpositive Boolean face interactions -/

@[expose] public section
namespace FaceSwitch

/-- **The signed square interaction sums opposite corners and subtracts the two remaining values.**
The selected bits at the two named axes specify the corner serving as the origin;
other bits come from the given background. Only different axes are constrained.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean input coordinates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies Boolean inputs. The
oriented square test is local. Defined here. -/
def square {I : Type*} [DecidableEq I] (f : (I → Bool) → ℝ) (i j : I) (x : I → Bool)
    (a b : Bool) : ℝ :=
  let c := fun u v => f (Function.update (Function.update x i u) j v)
  c a b+c (!a) (!b)-c a (!b)-c (!a) b

/-- **A signed walk toggles parity on every opposite-axis edge.**
Walking in the reverse direction has the same parity.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean input coordinates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives input coordinates. The
signed constraints and walks are local. Defined here. -/
inductive Walk {I : Type*} (E : I → I → Bool → Prop) : I → I → Bool → Prop
  | nil (i) : Walk E i i false
  | edge {i j b} : E i j b → Walk E i j b
  | rev {i j b} : Walk E i j b → Walk E j i b
  | join {i j k a b} : Walk E i j a → Walk E j k b → Walk E i k (a ^^ b)

/-- **A switch orientation exists exactly in the absence of an odd signed closed walk.**
Positive and negative mixed differences respectively require unequal and equal
choice bits at their endpoints. Parallel faces can demand incompatible signs. When
one solution exists, every other is obtained by complementing whole connected
components, independently even for isolated axes. All backgrounds are tested.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean input coordinates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the cube. The sign
obstruction and component freedoms are local. Proved here. -/
theorem orient {I : Type*} [DecidableEq I] (f : (I → Bool) → ℝ) :
    let ok := fun s : I → Bool => ∀ i j,i ≠ j → ∀ x,square f i j x (s i) (s j) ≤ 0
    let E := fun i j (b : Bool) => i ≠ j ∧ ∃ x,if b then 0 < square f i j x false false
      else square f i j x false false < 0
    ((∃ s,ok s) ↔ ∀ i,¬Walk E i i true) ∧
      ∀ s,ok s → ∀ t,(ok t ↔ ∀ i j b,Walk E i j b → (s i ^^ t i)=(s j ^^ t j)) := by
  classical
  intro ok E
  have never (a : Bool) : a ≠ (a ^^ true) := by cases a <;> decide
  have sign i j x a b : square f i j x a b=
      if a=b then square f i j x false false else -square f i j x false false := by
    cases a <;> cases b <;> simp [square] <;> ring
  have step s : ok s ↔ ∀ i j b,E i j b → s j=(s i ^^ b) := by
    constructor
    · intro h i j b ⟨ne,x,cond⟩; have le := h i j ne x; rw [sign] at le
      cases l : s i <;> cases r : s j <;> cases b <;> simp_all <;> linarith
    · intro h i j ne x; rw [sign]; split_ifs with eq
      · by_contra! pos; have e := h i j true ⟨ne,x,pos⟩
        rw [eq] at e; exact never _ e
      · by_contra! neg; have m : square f i j x false false < 0 := by linarith
        have e := h i j false ⟨ne,x,m⟩; simp at e; exact eq e.symm
  have path {s} (h : ok s) {i j b} (w : Walk E i j b) : s j=(s i ^^ b) := by
    induction w with
    | nil => simp
    | edge e => exact (step _).1 h _ _ _ e
    | @rev i j b _ ih => rw [ih]; cases s i <;> cases b <;> rfl
    | @join i j k a b _ _ l r => rw [r,l,Bool.xor_assoc]
  constructor
  · constructor
    · rintro ⟨s,h⟩ i w; exact never _ (path h w)
    · intro clean
      let C : Setoid I := ⟨fun i j => ∃ b,Walk E i j b,⟨fun i => ⟨_,.nil i⟩,
        fun ⟨b,w⟩ => ⟨b,.rev w⟩,fun ⟨_,v⟩ ⟨_,w⟩ => ⟨_,.join v w⟩⟩⟩
      let root := fun i : I => (Quotient.mk C i).out
      have rooted (i : I) : ∃ b,Walk E (root i) i b :=
        Quotient.exact (Quotient.out_eq (Quotient.mk C i))
      choose s track using rooted
      have unique {i j a b} (v : Walk E i j a) (w : Walk E i j b) : a=b := by
        have z := v.join w.rev; cases a <;> cases b <;> first | rfl | exact (clean _ z).elim
      refine ⟨s,(step s).2 ?_⟩; intro i j b edge
      have q : Quotient.mk C i=Quotient.mk C j := Quotient.sound ⟨b,Walk.edge edge⟩
      have eq : root i=root j := congrArg Quotient.out q
      have w := (track i).join (Walk.edge edge); rw [eq] at w
      exact unique (track j) w
  · intro s good t; constructor
    · intro fit i j b w; rw [path good w,path fit w]; cases s i <;> cases t i <;> cases b <;> rfl
    · intro const; apply (step t).2; intro i j b edge
      have eq := const _ _ _ (Walk.edge edge); have z := (step s).1 good _ _ _ edge
      have cancel (a c d b : Bool) : (a ^^ c)=((a ^^ b) ^^ d) → d=(c ^^ b) := by
        cases a <;> cases b <;> cases c <;> cases d <;> decide
      rw [z] at eq; exact cancel _ _ _ _ eq

end FaceSwitch
