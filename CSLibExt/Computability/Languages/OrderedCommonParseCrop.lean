/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Algebra.Free
import Mathlib.Tactic

/-! # Largest common crop of two ordered leaf-labelled binary trees -/

@[expose] public section
namespace CommonCrop
open FreeMagma

/-- **A nonempty crop keeps one side of a fork or combines surviving crops in order.**
A leaf can only retain its own label. Contracting a one-sided fork promotes the
selected child. Different occurrences may carry the same label.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered full binary parse shapes. Defined here. -/
inductive Crop {A : Type*} : FreeMagma A → FreeMagma A → Prop where
  | leaf (a : A) : Crop (.of a) (.of a)
  | left {u l r} : Crop u l → Crop u (.mul l r)
  | right {u l r} : Crop u r → Crop u (.mul l r)
  | both {u v l r} : Crop u l → Crop v r → Crop (.mul u v) (.mul l r)

/-- **Crop size is the number of retained leaf occurrences.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the terminals of a binary parse. Defined here. -/
def size {A : Type*} : FreeMagma A → Nat | .of _ => 1 | .mul l r => size l+size r

/-- **Two labelled leaves contribute one retained occurrence if their labels agree.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
tree terminals. Defined here. -/
def single {A : Type*} [DecidableEq A] (a b : A) := if a=b then 1 else 0
/-- **A split retains both positive child sizes or contributes no candidate.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the two children of a fork. Defined here. -/
def paired (a b : Nat) := if a=0 ∨ b=0 then 0 else a+b

/-- **The common size tests unilateral contractions and a simultaneous ordered split.**
Zero means that no nonempty common crop exists. A simultaneous split contributes
only when both child pairs have a nonempty common crop.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the two ordered child positions. Defined here. -/
def best {A : Type*} [DecidableEq A] : FreeMagma A → FreeMagma A → Nat
  | .of a,.of b => single a b
  | .of a,.mul l r => max (best (.of a) l) (best (.of a) r)
  | .mul l r,.of a => max (best l (.of a)) (best r (.of a))
  | .mul l r,.mul u v => max (max (best l (.mul u v)) (best r (.mul u v)))
      (max (max (best (.mul l r) u) (best (.mul l r) v))
        (paired (best l u) (best r v)))
termination_by x y => size x+size y
decreasing_by all_goals have pos (t : FreeMagma A) : 0<size t := by induction t <;> simp_all [size]
              all_goals simp only [size]; first | omega | grind

/-- **The recurrence attains the largest common crop and detects disjoint leaf alphabets.**
The two trees are nonempty, ordered and binary. When no common leaf label exists the
answer is zero. Otherwise the optimum has witnesses in both input trees, and no
common crop has more leaves. The always-available value zero denotes discarding both
trees completely and is not the size of a nonempty tree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
full binary parse shapes. Proved here. -/
theorem largest {A : Type*} [DecidableEq A] (x y : FreeMagma A) :
    IsGreatest {n | n=0 ∨ ∃ z,Crop z x ∧ Crop z y ∧ size z=n} (best x y) ∧
    (best x y=0 ↔ ¬∃ a : A,Crop (.of a) x ∧ Crop (.of a) y) := by
  classical
  let cand (x y : FreeMagma A) (n : Nat) := n=0 ∨ ∃ z,Crop z x ∧ Crop z y ∧ size z=n
  have lift {x y x' y' : FreeMagma A} (h : ∀ z,Crop z x → Crop z y → Crop z x' ∧ Crop z y')
      {n} : cand x y n → cand x' y' n := by
    rintro (rfl|⟨z,l,r,rfl⟩); · exact Or.inl rfl
    exact Or.inr ⟨z,(h _ l r).1,(h _ l r).2,rfl⟩
  have mx {x y : FreeMagma A} {a b} (p : cand x y a) (q : cand x y b) : cand x y (max a b) := by
    rcases le_total a b with h|h <;> simp_all
  have positive (t : FreeMagma A) : 0<size t := by induction t <;> simp_all [size]
  have opt (x y : FreeMagma A) : IsGreatest {n | cand x y n} (best x y) := by
    induction x,y using best.induct with
    | case1 a b => rw [best,single]; by_cases e : a=b
                   · subst b; simp only [ite_true]; exact ⟨Or.inr ⟨_,.leaf _,.leaf _,rfl⟩,by
                       rintro n (rfl|⟨z,h,_,rfl⟩); · decide
                       cases h; exact le_rfl⟩
                   · rw [ite_eq_right e]; refine ⟨Or.inl rfl,?_⟩
                     rintro n (rfl|⟨z,h,g,rfl⟩); · exact le_rfl
                     cases h; cases g; contradiction
    | case2 a l r il ir =>
      rw [best]; refine ⟨mx (lift (fun _ h g => ⟨h,.left g⟩) il.1)
        (lift (fun _ h g => ⟨h,.right g⟩) ir.1),?_⟩
      rintro n (rfl|⟨z,h,g,rfl⟩); · exact Nat.zero_le _
      cases h; cases g with
      | left p => exact (il.2 (Or.inr ⟨_,.leaf _,p,rfl⟩)).trans (le_max_left ..)
      | right p => exact (ir.2 (Or.inr ⟨_,.leaf _,p,rfl⟩)).trans (le_max_right ..)
    | case3 l r a il ir =>
      rw [best]; refine ⟨mx (lift (fun _ h g => ⟨.left h,g⟩) il.1)
        (lift (fun _ h g => ⟨.right h,g⟩) ir.1),?_⟩
      rintro n (rfl|⟨z,h,g,rfl⟩); · exact Nat.zero_le _
      cases g; cases h with
      | left p => exact (il.2 (Or.inr ⟨_,p,.leaf _,rfl⟩)).trans (le_max_left ..)
      | right p => exact (ir.2 (Or.inr ⟨_,p,.leaf _,rfl⟩)).trans (le_max_right ..)
    | case4 l r u v l0 r0 u0 v0 lu rv =>
      rw [best]; refine ⟨mx (mx (lift (fun _ h g => ⟨.left h,g⟩) l0.1)
        (lift (fun _ h g => ⟨.right h,g⟩) r0.1)) (mx (mx (lift (fun _ h g => ⟨h,.left g⟩) u0.1)
        (lift (fun _ h g => ⟨h,.right g⟩) v0.1)) ?_),?_⟩
      · unfold paired; split_ifs with zero; · exact Or.inl rfl
        obtain ⟨z,zl,zu,sz⟩ := lu.1.resolve_left (fun h => zero (Or.inl h))
        obtain ⟨w,wr,wv,sw⟩ := rv.1.resolve_left (fun h => zero (Or.inr h))
        exact Or.inr ⟨_,.both zl wr,.both zu wv,by simp [size,sz,sw]⟩
      · rintro n (rfl|⟨z,h,g,rfl⟩); · exact Nat.zero_le _
        cases h with
        | left z => have b := l0.2 (Or.inr ⟨_,z,g,rfl⟩); omega
        | right z => have b := r0.2 (Or.inr ⟨_,z,g,rfl⟩); omega
        | both p q => cases g with
          | left z => have b := u0.2 (Or.inr ⟨_,.both p q,z,rfl⟩); omega
          | right z => have b := v0.2 (Or.inr ⟨_,.both p q,z,rfl⟩); omega
          | both a b => have i := lu.2 (Or.inr ⟨_,p,a,rfl⟩); have j := rv.2 (Or.inr ⟨_,q,b,rfl⟩)
                        rename_i x y; have e := positive x; have f := positive y
                        simp only [size,paired]; split_ifs <;> omega
  have leafOf {a b z : FreeMagma A} (h : Crop z a) (g : Crop z b) :
      ∃ i,Crop (.of i) a ∧ Crop (.of i) b := by
    have sub {t v : FreeMagma A} (crop : Crop t v) (i : A) : Crop (.of i) t → Crop (.of i) v := by
      induction crop with
      | leaf => exact id
      | left _ ih => exact fun m => .left (ih m)
      | right _ ih => exact fun m => .right (ih m)
      | both _ _ ih ig => intro p; cases p with
                          | left m => exact .left (ih m)
                          | right m => exact .right (ig m)
    have pick (t : FreeMagma A) : ∃ i,Crop (.of i) t := by
      induction t with
      | ih1 i => exact ⟨i,.leaf i⟩
      | ih2 x y hx _ => obtain ⟨i,p⟩ := hx; exact ⟨i,.left p⟩
    obtain ⟨i,m⟩ := pick z; exact ⟨i,sub h i m,sub g i m⟩
  refine ⟨opt x y,?_⟩; constructor
  · rintro e ⟨i,h,g⟩; have b := (opt x y).2 (Or.inr ⟨_,h,g,rfl⟩); change 1≤_ at b; omega
  · intro no; rcases (opt x y).1 with z|⟨u,h,g,e⟩; · exact z
    exact (no (leafOf h g)).elim

end CommonCrop
