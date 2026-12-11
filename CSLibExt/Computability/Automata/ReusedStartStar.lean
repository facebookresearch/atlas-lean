/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Language
import Mathlib.Tactic

/-! # Silent restarts to an accepting old start -/

@[expose] public section
namespace ReuseStar

/-- **Labels of finite paths with possibly silent edges.**
An edge contributes its entire list label to the word. A silent edge uses the empty list;
a letter edge uses a singleton. The empty path is available at its own vertex.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.7, pp. 83–84 and Theorem 2.6.3, pp. 50–52,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This relation records
the paths needed to analyze the proposed star machine. -/
inductive Path {Q A : Type*} (E : Q → List A → Q → Prop) (s : Q) : List A → Q → Prop
  | nil : Path E s [] s
  | snoc {u v p q} : Path E s u p → E p v q → Path E s (u++v) q

private theorem join {Q A : Type*} {E : Q → List A → Q → Prop} {s p q : Q} {u v}
    (a : Path E s u p) (b : Path E p v q) : Path E s (u++v) q := by
  induction b with
  | nil => simpa using a
  | snoc _ e ih => simpa [List.append_assoc] using Path.snoc ih e

/-- **Add a silent edge back to the existing start from each original final.**
The acceptance convention for the proposed machine is to accept at either an old final or
the old start itself. Ordinary incoming edges to the old start remain available.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.7, pp. 83–84 and Theorem 2.6.3, pp. 50–52,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the
modification posed in the exercise, without a fresh entry state. -/
def reset {Q A : Type*} (E : Q → List A → Q → Prop) (F : Q → Prop) (s p : Q) (v : List A)
    (q : Q) := E p v q ∨ (F p ∧ v=[] ∧ q=s)

/-- **The erroneous star accepts complete factors followed by one old return word.**
A return word labels an original path from the start back to itself. The empty return is
permitted. Thus making the old start final is sound precisely if every such return is
already a concatenation of original accepted words. This criterion permits some, but not
all, machines with incoming edges at the start.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.7, pp. 83–84 and Theorem 2.6.3, pp. 50–52,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The failure of the
construction is posed in the exercise. The exact excess language and the necessary and
sufficient condition are proved here. -/
theorem excess {Q A : Type*} (E : Q → List A → Q → Prop) (F : Q → Prop) (s : Q) :
    let acc := fun w => ∃ q, Path E s w q ∧ F q
    let star := fun w => ∃ xs : List (List A), (∀ x ∈ xs, acc x) ∧ xs.flatten=w
    let bad := fun w => ∃ q, Path (reset E F s) s w q ∧ (F q ∨ q=s)
    (∀ w, bad w ↔ ∃ u v, star u ∧ Path E s v s ∧ u++v=w) ∧
      ((∀ w, bad w ↔ star w) ↔ ∀ v, Path E s v s → star v) := by
  intro acc star bad
  have empty : star [] := ⟨[],by simp,rfl⟩
  have cat {u v} (h : star u) (g : star v) : star (u++v) := by
    obtain ⟨xs,h,rfl⟩ := h; obtain ⟨ys,g,rfl⟩ := g
    exact ⟨xs++ys,fun x hx => (List.mem_append.mp hx).elim (h x) (g x),by simp⟩
  have single {w} (h : acc w) : star w := ⟨[w],by simpa,by simp⟩
  have lift {p q : Q} {w} (h : Path E p w q) : Path (reset E F s) p w q := by
    induction h with | nil => exact .nil | snoc _ e ih => exact .snoc ih (Or.inl e)
  have restart {w q} (h : Path (reset E F s) s w q) (f : F q) : Path (reset E F s) s w s := by
    simpa using Path.snoc h (show reset E F s q [] s from Or.inr ⟨f,rfl,rfl⟩)
  have loop {w} (h : star w) : Path (reset E F s) s w s := by
    obtain ⟨xs,ok,rfl⟩ := h; induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨q,e,f⟩ := ok x (by simp)
      exact join (restart (lift e) f) (ih (fun y hy => ok y (by simp [hy])))
  have split {w q} (h : Path (reset E F s) s w q) : ∃ u v, star u ∧ Path E s v q ∧ u++v=w := by
    induction h with
    | nil => exact ⟨[],[],empty,.nil,rfl⟩
    | @snoc a b p q _ e ih =>
      obtain ⟨u,v,hu,hv,rfl⟩ := ih
      rcases e with old|⟨f,rfl,rfl⟩
      · exact ⟨u,v++b,hu,.snoc hv old,(List.append_assoc ..).symm⟩
      · exact ⟨u++v,[],cat hu (single ⟨p,hv,f⟩),.nil,rfl⟩
  have law (w) : bad w ↔ ∃ u v, star u ∧ Path E s v s ∧ u++v=w := by
    constructor
    · rintro ⟨q,h,f|rfl⟩
      · exact split (restart h f)
      · exact split h
    · rintro ⟨u,v,hu,hv,rfl⟩; exact ⟨s,join (loop hu) (lift hv),Or.inr rfl⟩
  refine ⟨law,?_,?_⟩
  · intro good v h; exact (good v).mp ⟨s,lift h,Or.inr rfl⟩
  · intro ret w; constructor
    · intro h; obtain ⟨u,v,hu,hv,rfl⟩ := (law w).mp h; exact cat hu (ret v hv)
    · intro h; exact ⟨s,loop h,Or.inr rfl⟩

end ReuseStar
