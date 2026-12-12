/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Nonadaptive tests that separate opposite verdicts on a finite pool -/

@[expose] public section
namespace QueryGain
open Finset

/-- **A conflict is an ordered false/true pair indistinguishable on all selected tests.**
Only pairs of samples in the given finite pool count. The order is fixed by the verdicts,
so an unresolved pair appears once, not twice.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes observations of
Boolean coordinates. Defined here. -/
def conflicts {X I : Type*} (W : Finset X) (v : X → Bool) (ask : I → X → Bool) (S : Finset I) :=
  (W ×ˢ W).filter (fun e => v e.1=false ∧ v e.2=true ∧ ∀ j ∈ S,ask j e.1=ask j e.2)

/-- **A test's gain counts previously unresolved opposite-verdict pairs it distinguishes.**
It depends on the selected set. In particular a previously used test contributes no new
separations, even if many opposite-verdict pairs differ on it.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes binary coordinate
tests. Defined here. -/
def gain {X I : Type*} (W : Finset X) (v : X → Bool) (ask : I → X → Bool) (S : Finset I) (i : I) :=
  ((conflicts W v ask S).filter (fun e => ask i e.1≠ask i e.2)).card

/-- **Zero conflicts characterize exact decoding, and query gains have diminishing returns.**
Every nonempty sufficient set of $k$ tests contains a test whose marginal gain times $k$
is at least the number of remaining conflicts. This is an averaging guarantee for one
step from any current set, not a claim that the resulting greedy test selection is optimal.
Sufficiency is required only on the supplied finite sample pool.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes decision-tree
inputs. Proved here. -/
theorem coverage {X I : Type*} [DecidableEq I] (W : Finset X) (v : X → Bool)
    (ask : I → X → Bool) (S T : Finset I) (i : I) :
    let C := conflicts W v ask
    (C S=∅ ↔ ∃ d : (I → Bool) → Bool,∀ x ∈ W,d (fun j => if j ∈ S then ask j x else false)=v x) ∧
    (C (insert i S)).card+gain W v ask S i=(C S).card ∧
    (S ⊆ T → gain W v ask T i≤gain W v ask S i) ∧
    (T.Nonempty → C T=∅ → ∃ j ∈ T,(C S).card≤T.card*gain W v ask S j) := by
  classical
  intro C; let obs (x : X) (j : I) := if j ∈ S then ask j x else false
  have eqv (x y : X) : obs x=obs y ↔ ∀ j ∈ S,ask j x=ask j y := by
    constructor
    · intro h j m; simpa [obs,m] using congrFun h j
    · intro h; funext j; by_cases m : j ∈ S <;> simp [obs,m,h]
  have memC (R : Finset I) (x y : X) : (x,y) ∈ C R ↔
      x ∈ W ∧ y ∈ W ∧ v x=false ∧ v y=true ∧ ∀ j ∈ R,ask j x=ask j y := by simp [C,conflicts]; tauto
  constructor
  · constructor
    · intro no; refine ⟨fun z => decide (∃ y ∈ W,v y=true ∧ obs y=z),?_⟩
      intro x m; change decide (∃ y ∈ W,v y=true ∧ obs y=obs x)=v x; cases hx : v x
      · simp only [decide_eq_false_iff_not,not_exists,not_and]; rintro y my hy h
        have pre := (eqv x y).1 h.symm
        have := (memC S x y).2 ⟨m,my,hx,hy,pre⟩; simp [no] at this
      · simp only [decide_eq_true_eq]; exact ⟨x,m,hx,rfl⟩
    · rintro ⟨d,ok⟩; apply eq_empty_iff_forall_notMem.mpr; rintro ⟨x,y⟩ m
      obtain ⟨hx,hy,vx,vy,agree⟩ := (memC S ..).1 m
      have h := congrArg d ((eqv ..).2 agree); change d (obs x)=d (obs y) at h
      have a := ok x hx; have b := ok y hy; change d (obs x)=v x at a; change d (obs y)=v y at b
      grind
  · have split : C (insert i S)=(C S).filter (fun e => ask i e.1=ask i e.2) := by
      ext ⟨x,y⟩; simp [C,conflicts]; tauto
    have add := card_filter_add_card_filter_not (s:=C S) (fun e => ask i e.1=ask i e.2)
    refine ⟨by simpa [split,gain,C] using add,?_,?_⟩
    · intro sub; apply card_le_card; intro e m; obtain ⟨c,ne⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨(mem_filter.mpr ⟨(mem_filter.mp c).1,(mem_filter.mp c).2.1,
        (mem_filter.mp c).2.2.1,fun j h => (mem_filter.mp c).2.2.2 j (sub h)⟩),ne⟩
    · intro non no; let D (j : I) := (C S).filter (fun e => ask j e.1≠ask j e.2)
      have covers : C S ⊆ T.biUnion D := by
        rintro ⟨x,y⟩ m; obtain ⟨hx,hy,vx,vy,_⟩ := (memC S ..).1 m
        by_contra h; have agree : ∀ j ∈ T,ask j x=ask j y := by
          intro j hj; by_contra d; exact h (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨m,d⟩⟩)
        have := (memC T x y).2 ⟨hx,hy,vx,vy,agree⟩; simp [no] at this
      obtain ⟨j,m,big⟩ := exists_max_image T (fun j => (D j).card) non
      refine ⟨j,m,?_⟩; have bound := (card_le_card covers).trans card_biUnion_le
      have more := Finset.sum_le_sum (fun k (hk : k ∈ T) => big k hk)
      exact bound.trans (by simpa [D,gain,C] using more)

end QueryGain
