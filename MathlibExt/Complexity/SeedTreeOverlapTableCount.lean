/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Counting named-seed success rows subject to overlaps on tree edges -/

@[expose] public section
namespace SeedTree
open Finset

/-- **A row node prescribes its own true-column count and its overlap with the parent's row.**
Empty subtrees specify no rows. For the root, use the full seed universe as its parent
and set the requested overlap equal to the root row size.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes acceptance under
random choices. Defined here. -/
inductive Spec where | empty | node (size overlap : Nat) (l r : Spec)

/-- **A table chooses the actual set of named successful seeds at every row.**
Rows at different occurrences need not choose different subsets.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines acceptance with
randomness. Defined here. -/
abbrev Table (N : Nat) : Spec → Type
  | .empty => Unit | .node _ _ l r => Finset (Fin N) × Table N l × Table N r

/-- **The finite domain enumerates all full tables before imposing the edge observations.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the finite-choice
setting. Defined here. -/
@[instance_reducible] def domain (N : Nat) : (t : Spec) → Fintype (Table N t)
  | .empty => inferInstanceAs (Fintype Unit)
  | .node _ _ l r => letI := domain N l; letI := domain N r
                      inferInstanceAs (Fintype (Finset (Fin N) × Table N l × Table N r))

/-- **A fitted table realizes each prescribed row size and each parent-child overlap.**
There are no other constraints, in particular none between two siblings.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes acceptance for
separate inputs. Defined here. -/
def fits {N : Nat} : (t : Spec) → Finset (Fin N) → Table N t → Bool
  | .empty,_,_ => true
  | .node k a l r,P,(S,x,y) => decide (S.card=k ∧ (P ∩ S).card=a) && fits l S x && fits r S y

/-- **The table count is a product of local choices inside and outside the parent set.**
Asking for more shared seeds than total successes is impossible, even though natural
subtraction would truncate the residual request to zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the acceptance model.
Defined here. -/
def ways (N : Nat) : Spec → Nat → Nat
  | .empty,_ => 1
  | .node k a l r,p => (if a≤k then p.choose a*(N-p).choose (k-a) else 0)*ways N l k*ways N r k

/-- **A locally feasible edge must fit its demands inside and outside the parent row.**
This predicate checks the same inequalities on every child edge.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the finite-choice
setting. Defined here. -/
def possible (N : Nat) : Spec → Nat → Prop
  | .empty,_ => True
  | .node k a l r,p => a≤k ∧ a≤p ∧ k-a≤N-p ∧ possible N l k ∧ possible N r k

/-- **Local edge consistency suffices on a tree and the product counts every compatible table.**
For every edge, the overlap must fit in both rows and the new successes must fit outside
the parent. These conditions are necessary and sufficient simultaneously, not just one
edge at a time. Each successful table records the identities of its columns.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes computations whose
transitions are chosen by fair coin flips. Proved here. -/
theorem census (N : Nat) (t : Spec) (P : Finset (Fin N)) :
    let _ := domain N t
    (univ.filter (fun x : Table N t => fits t P x=true)).card=ways N t P.card ∧
      (possible N t P.card ↔ ∃ T,fits t P T=true) := by
  classical
  intro _
  let inst (s : Spec) := domain N s
  have localLaw (P : Finset (Fin N)) (k a : Nat) :
      (univ.filter (fun S : Finset (Fin N) => S.card=k ∧ (P ∩ S).card=a)).card=
        if a≤k then P.card.choose a*(N-P.card).choose (k-a) else 0 := by
    let F := univ.filter (fun S : Finset (Fin N) => S.card=k ∧ (P ∩ S).card=a)
    have mem (S) : S ∈ F ↔ S.card=k ∧ (P ∩ S).card=a := by simp [F]
    by_cases h : a≤k
    · rw [ite_eq_left h,←card_powersetCard a P,
        ←show (Pᶜ).card=N-P.card by rw [card_compl,Fintype.card_fin],
        ←card_powersetCard (k-a) Pᶜ,
        ←card_product]; change F.card=_
      apply card_bij' (fun S _ => (P ∩ S,S \ P)) (fun x _ => x.1 ∪ x.2)
      · intro S sm; obtain ⟨sz,ov⟩  := (mem S).1 sm
        rw [mem_product,mem_powersetCard,mem_powersetCard]
        refine ⟨⟨inter_subset_left,ov⟩,⟨?_,?_⟩⟩
        · intro i m; exact mem_compl.mpr (mem_sdiff.mp m).2
        · have eq := card_sdiff_add_card_inter S P; rw [inter_comm S P,ov,sz] at eq
          change (S \ P).card=k-a; omega
      · rintro ⟨x,y⟩ m
        obtain ⟨⟨xp,xsz⟩,yp,ysz⟩ := (mem_product.mp m).imp mem_powersetCard.mp mem_powersetCard.mp
        have dis : Disjoint x y := by
          apply disjoint_left.mpr; intro i ix iy; exact (mem_compl.mp (yp iy)) (xp ix)
        have eq : P ∩ (x ∪ y)=x := by ext; simp only [mem_inter,mem_union]; grind [mem_compl]
        rw [mem,card_union_of_disjoint dis,xsz,ysz,eq,xsz]; omega
      · intro S _; ext; simp only [mem_inter,mem_union,mem_sdiff]; tauto
      · rintro ⟨x,y⟩ m
        obtain ⟨⟨xp,_⟩,yp,_⟩ := (mem_product.mp m).imp mem_powersetCard.mp mem_powersetCard.mp
        apply Prod.ext <;> ext <;> simp only [mem_inter,mem_union,mem_sdiff] <;> grind [mem_compl]
    · rw [ite_eq_right h,card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr; intro S sm
      obtain ⟨sz,ov⟩  := (mem S).1 sm
      have le : (P ∩ S).card≤S.card := card_le_card (inter_subset_right (s₁:=P) (s₂:=S)); omega
  have exactCount (s : Spec) (p : Finset (Fin N)) :
      (univ.filter (fun x : Table N s => fits s p x=true)).card=
      ways N s p.card := by
    induction s generalizing p with
    | empty => simp [fits,ways,Table]
    | node k a l r il ir =>
      rw [card_filter]; change (∑ z : Finset (Fin N) × Table N l × Table N r,_) = _
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      let good (S : Finset (Fin N)) := S.card=k ∧ (p ∩ S).card=a
      have inside (S : Finset (Fin N)) :
          (∑ x : Table N l,∑ y : Table N r,if fits (.node k a l r) p (S,x,y) then 1 else 0)=
          if good S then ways N l k*ways N r k else 0 := by
        by_cases h : good S
        · rw [ite_eq_left h]; have sz := h.1; unfold good at h
          have f (x y) : (if fits (.node k a l r) p (S,x,y) then 1 else 0)=
              (if fits l S x then 1 else 0)*(if fits r S y then 1 else 0) := by
            simp [fits,h]; split_ifs <;> simp_all
          simp only [f,←mul_sum,←sum_mul,sum_boole,Nat.cast_id,il,ir,sz]
        · have no : ¬(S.card=k ∧ (p ∩ S).card=a) := h
          simp only [fits,decide_eq_false no,Bool.false_and,Bool.false_eq_true,ite_false,
            sum_const_zero,ite_eq_right h]
      simp only [inside]; rw [←sum_filter,sum_const]; simp only [nsmul_eq_mul,Nat.cast_id];
      rw [show (filter good univ).card=_ from localLaw p k a]; simp [ways,mul_assoc]
  have exist (u : Spec) (p : Nat) : possible N u p ↔ 0<ways N u p := by
    induction u generalizing p with
    | empty => exact ⟨fun _ => Nat.zero_lt_one,fun _ => trivial⟩
    | node k a l r il ir =>
      have ch (n j : Nat) : 0<n.choose j ↔ j≤n := ⟨fun pos => by_contra fun h =>
        (Nat.ne_of_gt pos) (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)),Nat.choose_pos⟩
      by_cases h : a≤k <;> simp [possible,ways,h,ch,il,ir]; tauto
  refine ⟨exactCount ..,?_⟩; rw [exist,←exactCount,card_pos]; simp [Finset.Nonempty]

end SeedTree
