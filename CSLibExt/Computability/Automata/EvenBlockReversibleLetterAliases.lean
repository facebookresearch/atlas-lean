/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

/-! # What an odd endpoint adds to a two-letter camera -/

@[expose] public section
namespace BlockAlias

/-- **Run a word of reversible letters, with the latest letter stored first.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic runs. The block-camera convention is local. Defined here. -/
def run {A Q : Type*} (F : A → Equiv.Perm Q) : List A → Q → Q
  | [],x => x | a::w,x => F a (run F w x)

/-- **Competing reversible alphabets with identical two-letter tables separate on every odd read.**
Assume the reference can take any state to any other by an even-length word. A
fixed letter gives a single permutation of states relating all possible odd-word
readouts of the two tables. Either the tables agree or every odd word disagrees
at every starting state. Thus one odd word measured at just one state separates
the alternatives, not merely an entire third-tick table. No commutation of
individual letters or cyclic state coordinates is required.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state transitions. The even-block alias and teaching result is local. Proved here. -/
theorem oddRead {A Q : Type*} (F G : A → Equiv.Perm Q) (anchor : A)
    (reach : ∀ x y : Q, ∃ w,(w.length%2=0) ∧ run F w x=y)
    (pair : ∀ a b x, G b (G a x)=F b (F a x)) :
    let T := (F anchor).trans (G anchor).symm
    (∀ w x,run G w x=if w.length%2=0 then run F w x else T (run F w x)) ∧
      (F=G ∨ ∀ w : List A,w.length%2=1 → ∀ x,run F w x≠run G w x) ∧
      (∀ H : A → Equiv.Perm Q,(∀ a b x,H b (H a x)=F b (F a x)) →
        ∀ w : List A,w.length%2=1 → ∀ x,run H w x=run G w x → H=G) := by
  intro T
  have normal (D E : A → Equiv.Perm Q) (same : ∀ a b x,E b (E a x)=D b (D a x)) :
      let S := (D anchor).trans (E anchor).symm
      (∀ w x,run E w x=if w.length%2=0 then run D w x else S (run D w x)) ∧
        (∀ a x,E a x=S (D a x)) ∧ ∀ a x,E a (S x)=D a x := by
    intro S
    have e a x : E a x=S (D a x) := by apply (E anchor).injective; simpa [S] using same a anchor x
    have d a x : E a (S x)=D a x := by
      obtain ⟨v,rfl⟩ := (D anchor).surjective x; rw [←e,same]
    refine ⟨?_,e,d⟩; intro w; induction w with
    | nil => intro x; rfl
    | cons a w ih => intro x; simp only [run,List.length_cons,ih x]
                     by_cases h : w.length%2=0 <;> split_ifs <;>
                       first | omega | exact e .. | exact d ..
  have first := (normal F G pair).1
  have rigid (D E : A → Equiv.Perm Q) (same : ∀ a b x,E b (E a x)=D b (D a x))
      (re : ∀ x y : Q,∃ w,w.length%2=0 ∧ run D w x=y) (w : List A) (odd : w.length%2=1) x
      (equal : run E w x=run D w x) : E=D := by
    let S := (D anchor).trans (E anchor).symm
    obtain ⟨runs,e,d⟩ := normal D E same; let z := run D w x
    have fix : S z=z := by
      have h := runs w x; rw [ite_eq_right (by omega)] at h; exact h.symm.trans equal
    have move v (eq : S v=v) a : S (D a v)=D a v := by rw [←e,←d a v,eq]
    have transport (v : List A) : S (run D v z)=run D v z := by
      induction v with | nil => exact fix | cons a v ih => exact move _ ih a
    have all y : S y=y := by obtain ⟨v,_,h⟩ := re z y; rw [←h]; exact transport _
    funext a; ext y; exact (e _ _).trans (all _)
  refine ⟨first,?_,?_⟩
  · by_cases eq : F=G; · exact Or.inl eq
    right; intro w h x e; exact eq (rigid _ _ pair reach _ h _ e.symm).symm
  · intro H h w odd x obs
    apply rigid G H (fun a b y => (h a b y).trans (pair a b y).symm) _ w odd x obs
    intro i j; obtain ⟨v,ev,hv⟩ := reach i j; exact ⟨v,ev,by rw [first,ite_eq_left ev,hv]⟩

/-- **The single-state odd read can have as many valid answers as there are states.**
On a finite binary register let letters translate by the supplied mask. Each
possible hidden mask gives another alphabet with the same full two-letter tables
and a different answer on the zero letter at the zero state. Any net translation
is available in an even-length word on the reference alphabet.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
finite-state runs. The sharp alias family is local. Proved here. -/
theorem fullFamily (n : Nat) :
    let V := Fin n → Bool
    ∃ F : V → V → Equiv.Perm V,
      (∀ h i j x,F h j (F h i x)=F (fun _ => false) j (F (fun _ => false) i x)) ∧
      (∀ h,F h (fun _ => false) (fun _ => false)=h) ∧
      ∀ x y : V,∃ w : List V,w.length%2=0 ∧ run (F (fun _ => false)) w x=y := by
  intro V
  let F (h i : V) : Equiv.Perm V :=
    { toFun := fun x k => (x k ^^ i k) ^^ h k
      invFun := fun x k => (x k ^^ i k) ^^ h k
      left_inv := by intro x; funext k; dsimp only; cases x k <;> cases i k <;> cases h k <;> rfl
      right_inv := by intro x; funext k; dsimp only; cases x k <;> cases i k <;> cases h k <;> rfl }
  refine ⟨F,?_,?_,?_⟩
  · intro h i j x; funext k; dsimp [F]; cases x k <;> cases i k <;> cases j k <;> cases h k <;> rfl
  · intro h; funext k; dsimp [F]; cases h k <;> rfl
  · intro x y; refine ⟨[fun k => x k ^^ y k,fun _ => false],by change 2%2=0; rfl,?_⟩
    funext k; dsimp [run,F]; cases x k <;> cases y k <;> rfl

end BlockAlias
