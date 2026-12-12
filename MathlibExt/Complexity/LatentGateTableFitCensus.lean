/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Counting completions of hidden gate truth tables on a batch of inputs -/

@[expose] public section
namespace GateFit
open Finset

/-- **The observed leaves of a formula carry their value on every test input.**
Each internal occurrence has two distinguished child positions and its own unknown table.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies Boolean circuit
evaluation. Defined here. -/
inductive Shape (I : Type*) where | leaf (v : I → Bool) | gate (l r : Shape I)

/-- **An implementation selects a full four-bit truth table at each internal occurrence.**
Two implementations agreeing on the sample still count separately if they differ on
any unseen table entry. There is no gate table to choose at a leaf.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes Boolean gate
evaluation. Defined here. -/
abbrev Impl {I : Type*} : Shape I → Type
  | .leaf _ => Unit | .gate l r => ((Bool × Bool) → Bool) × Impl l × Impl r

/-- **The finite domain enumerates actual choices of all internal truth tables.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the gate setting.
Defined here. -/
@[instance_reducible] def domain {I : Type*} : (s : Shape I) → Fintype (Impl s)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .gate l r => letI := domain l; letI := domain r
                 inferInstanceAs (Fintype (((Bool × Bool) → Bool) × Impl l × Impl r))

/-- **Evaluation of one implementation produces the whole root observation vector.**
A table is held fixed across all rows of the test batch.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines evaluation by gate
functions. Defined here. -/
def eval {I : Type*} : (s : Shape I) → Impl s → I → Bool
  | .leaf v,_ => v | .gate l r,(op,x,y) => fun i => op (eval l x i,eval r y i)

/-- **The local factor counts the gate tables mapping two supplied child vectors to the target.**
A repeated pair of child bits cannot have two different target values. Every absent pair
leaves one Boolean table entry free.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the Boolean gate
model. Defined here. -/
def localCount {I : Type*} [Fintype I] (a b z : I → Bool) :=
  let tag := fun i => (a i,b i)
  if ∀ i j,tag i=tag j → z i=z j then 2^(4-(univ.image tag).card) else 0

/-- **The fit count sums over the unobserved output vectors of the two child occurrences.**
Subtree implementations are independent, but each candidate must match all rows at once.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source specifies compositions of
Boolean gates. Defined here. -/
noncomputable def ways {I : Type*} [Fintype I] [DecidableEq I] : Shape I → (I → Bool) → Nat
  | .leaf v,z => if v=z then 1 else 0
  | .gate l r,z => ∑ a : I → Bool,∑ b : I → Bool,ways l a*ways r b*localCount a b z

/-- **The recurrence counts all full implementations with exactly the specified root observations.**
Hidden internal bits are not supplied or treated as independent guesses. An empty sample
distinguishes no implementations and still counts all unspecified truth-table entries.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes Boolean gate
evaluations. Proved here. -/
theorem census {I : Type*} [Fintype I] [DecidableEq I] (t : Shape I) (z : I → Bool) :
    let _ := domain t
    (univ.filter (fun p : Impl t => eval t p=z)).card=ways t z := by
  classical
  intro _
  let inst (s : Shape I) := domain s
  have cell (a b z : I → Bool) :
      (univ.filter (fun op : Bool × Bool → Bool => (fun i => op (a i,b i))=z)).card=
        localCount a b z := by
    let tag (i) := (a i,b i); let S := univ.image tag
    let F := univ.filter (fun op : Bool × Bool → Bool => (fun i => op (tag i))=z)
    by_cases h : ∀ i j,tag i=tag j → z i=z j
    · have prescribed (u : S) : ∃ i,tag i=u.val := by
        obtain ⟨i,_,e⟩ := mem_image.mp u.property; exact ⟨i,e⟩
      choose pick valid using prescribed
      let e : F ≃ (↥(Sᶜ) → Bool) := {
        toFun := fun p i => p.val i
        invFun := fun g => ⟨fun u => if m : u ∈ S then z (pick ⟨u,m⟩) else g ⟨u,by simpa using m⟩,by
          apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; funext i
          have m : tag i ∈ S := mem_image_of_mem _ (mem_univ _)
          simp [m,h _ i (valid ⟨tag i,m⟩)]⟩
        left_inv := by intro p; apply Subtype.ext; funext u; by_cases m : u ∈ S
                       · have eq := congrFun (mem_filter.mp p.property).2 (pick ⟨u,m⟩)
                         simpa [m,valid] using eq.symm
                       · simp [m]
        right_inv := by intro g; funext u; simp [show u.val ∉ S from mem_compl.mp u.property] }
      have card := Fintype.card_congr e
      rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,card_compl] at card
      change F.card=if ∀ i j,tag i=tag j → z i=z j then 2^(4-S.card) else 0
      rw [ite_eq_left h]; simpa only [Fintype.card_bool,Fintype.card_prod] using card
    · have empty : F=∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro p m; apply h; intro i j eq
        have e := (mem_filter.mp m).2; exact (congrFun e i).symm.trans (eq ▸ congrFun e j)
      change F.card=if ∀ i j,tag i=tag j → z i=z j then 2^(4-S.card) else 0
      rw [ite_eq_right h,empty,card_empty]
  have group (u : Shape I) (v : Impl u → I → Bool) (f : (I → Bool) → Nat) :
      (∑ x : Impl u,f (v x))=∑ a : I → Bool,(univ.filter (fun x => v x=a)).card*f a := by
    rw [←sum_fiberwise univ v (fun x => f (v x))]; apply sum_congr rfl; intro a _
    calc _ = ∑ _ ∈ univ.filter (fun x => v x=a),f a := by
           apply sum_congr rfl; intro x m; rw [(mem_filter.mp m).2]
         _ = _ := by simp
  induction t generalizing z with
  | leaf v => change (univ.filter (fun _ : Unit => v=z)).card=_; by_cases h : v=z <;> simp [ways,h]
  | gate l r il ir =>
    rw [card_filter]; change (∑ p : ((Bool × Bool) → Bool) × Impl l × Impl r,_) = _
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [sum_comm]
    apply Eq.trans ?_ (show _=ways (.gate l r) z from rfl)
    calc
      _ = ∑ x : Impl l,∑ y : Impl r,localCount (eval l x) (eval r y) z := by
        apply sum_congr rfl; intro x _; rw [sum_comm]; apply sum_congr rfl; intro y _
        rw [←cell,sum_boole]; rfl
      _ = _ := by
        rw [group l (eval l) (fun a => ∑ y : Impl r,localCount a (eval r y) z)]
        apply sum_congr rfl; intro a _; rw [il,group r (eval r) (fun b => localCount a b z),mul_sum]
        apply sum_congr rfl; intro b _; rw [ir,Nat.mul_assoc]

end GateFit
