/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Free
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Statistics
open Finset
open scoped BigOperators

/-- **Squared-error pruning has an exact threshold for collapsing a binary regression tree.**
Each original leaf carries one real observation. For every real $a$, the total squared loss of
the $n$ observations at $a$ equals the loss at their mean plus $n(a-\text{mean})^2$. A pruning
either collapses a node to its sample mean or retains both children. For any real price $v$
per resulting leaf, the minimum of total squared error plus $v$ per leaf is attained, and it
obeys the recursion taking, at a fork, the lesser of the collapse cost and the sum of the
children's optima. The smallest price $v\ge0$ making root collapse optimal is the maximum of zero
and the decrease in squared error divided by the number of additional leaves, taken over all
nontrivial prunings.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.22, p. 87, asks about truncating a sign decision tree at a
fixed depth. The optimal data-dependent pruning of an arbitrary binary tree of real observations
with a leaf penalty, and the critical penalty at which the root alone is optimal, are proved
here. -/
theorem binary_regression_tree_pruning (tree : FreeMagma ℝ) :
    let ys : FreeMagma ℝ → List ℝ := FreeMagma.rec (fun y => [y]) (fun _ _ L R => L++R)
    let loss := fun t a => ((ys t).map fun y => (y-a)^2).sum
    let mean := fun t => (ys t).sum/(ys t).length
    let C := fun t => loss t (mean t)
    let join := fun (u : (ℕ × ℝ) × (ℕ × ℝ)) => (u.1.1+u.2.1,u.1.2+u.2.2)
    let cuts : FreeMagma ℝ → Finset (ℕ × ℝ) := FreeMagma.rec (fun y => {(1,C (.of y))})
      (fun L R l r => insert (1,C (.mul L R)) ((l×ˢr).image join))
    let best := fun (v : ℝ) => FreeMagma.rec (fun y => C (.of y)+v)
      (fun L R a b => min (C (.mul L R)+v) (a+b)) tree
    let scores := insert 0 (((cuts tree).filter (fun u => 1<u.1)).image
      (fun u => (C tree-u.2)/((u.1:ℝ)-1)))
    let critical := scores.max' (insert_nonempty ..)
    (∀ a,loss tree a=C tree+(ys tree).length*(a-mean tree)^2) ∧
      (∀ v,IsLeast ((cuts tree).image (fun u => u.2+v*(u.1:ℝ)) : Set ℝ) (best v)) ∧
      IsLeast {v : ℝ | 0≤v ∧ best v=C tree+v} critical := by
  classical
  intro ys loss mean C join cuts best scores critical
  have len (t : FreeMagma ℝ) : 0<(ys t).length := by
    induction t using FreeMagma.rec with
    | of y => exact Nat.zero_lt_one
    | mul L R il ir => change 0<(ys L++ys R).length; rw [List.length_append]; omega
  have collapse t : (1,C t)∈cuts t := by
    cases t with
    | of y => exact mem_singleton_self _
    | mul L R => exact mem_insert_self ..
  have count t (u : ℕ × ℝ) (h : u∈cuts t) : 0<u.1 ∧ (u.1=1 → u.2=C t) := by
    induction t using FreeMagma.rec generalizing u with
    | of y => have e : u=(1,C (.of y)) := mem_singleton.mp h; simp [e]
    | mul L R il ir =>
      rcases mem_insert.mp h with e|e
      · simp [e]
      · obtain ⟨⟨l,r⟩,mem,rfl⟩ := mem_image.mp e
        have lp := (il l (mem_product.mp mem).1).1; have rp := (ir r (mem_product.mp mem).2).1
        dsimp only [join]; omega
  let val := fun (v : ℝ) (u : ℕ × ℝ) => u.2+v*(u.1:ℝ)
  let dp : ℝ → FreeMagma ℝ → ℝ := fun v t => FreeMagma.rec (fun y => C (.of y)+v)
    (fun L R a b => min (C (.mul L R)+v) (a+b)) t
  have opt v (t : FreeMagma ℝ) : IsLeast ((cuts t).image (val v) : Set ℝ) (dp v t) := by
    induction t using FreeMagma.rec with
    | of y => simp [cuts,dp,val]
    | mul L R il ir =>
      have combine l r : val v (join (l,r))=val v l+val v r := by dsimp [val,join]; push_cast; ring
      obtain ⟨l,hl,el⟩ := mem_image.mp il.1; obtain ⟨r,hr,er⟩ := mem_image.mp ir.1
      change IsLeast _ (min (C (.mul L R)+v) (dp v L+dp v R)); constructor
      · rcases le_total (C (.mul L R)+v) (dp v L+dp v R) with lo|lo
        · rw [min_eq_left lo]
          exact mem_image.mpr ⟨(1,C (.mul L R)),collapse (.mul L R),by simp [val]⟩
        · rw [min_eq_right lo]; apply mem_image.mpr
          refine ⟨join (l,r),mem_insert_of_mem (mem_image.mpr
            ⟨_,mem_product.mpr ⟨hl,hr⟩,rfl⟩),?_⟩
          rw [combine,el,er]
      · rintro _ hx; obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
        change u∈insert (1,C (.mul L R)) (((cuts L)×ˢ(cuts R)).image join) at hu
        rcases mem_insert.mp hu with e|e
        · rw [e]; simp [val]
        · obtain ⟨⟨p,q⟩,mem,rfl⟩ := mem_image.mp e; rw [combine]
          exact (min_le_right ..).trans (add_le_add
            (il.2 (mem_image_of_mem _ (mem_product.mp mem).1))
            (ir.2 (mem_image_of_mem _ (mem_product.mp mem).2)))
  have compare v : 0≤v ∧ best v=C tree+v ↔ ∀ z∈scores,z≤v := by
    have stop : val v (1,C tree)=C tree+v := by simp [val]
    have root : best v≤C tree+v := stop ▸ (opt v tree).2 (mem_image_of_mem _ (collapse tree))
    constructor
    · rintro ⟨vp,h⟩ z hz; rcases mem_insert.mp hz with rfl|hZ
      · exact vp
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hZ; obtain ⟨hm,lt⟩ := mem_filter.mp hu
        apply (div_le_iff₀ (sub_pos.mpr (show (1:ℝ)<u.1 by exact_mod_cast lt))).mpr
        have v0 : best v≤val v u := (opt v tree).2 (mem_image_of_mem _ hm)
        rw [h] at v0; dsimp only [val] at v0; linarith
    · intro h; refine ⟨h 0 (mem_insert_self ..),le_antisymm root ?_⟩
      obtain ⟨u,hm,e⟩ := mem_image.mp (opt v tree).1; change val v u=best v at e; rw [←e]
      by_cases one : u.1=1
      · simp [val,one,(count tree u hm).2 one]
      · have posCount := (count tree u hm).1
        have lt : 1<u.1 := by omega
        have z := h _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hm,lt⟩)))
        have pos : (0:ℝ)<u.1-1 := sub_pos.mpr (by exact_mod_cast lt)
        have v0 := (div_le_iff₀ pos).mp z; dsimp only [val]; linarith only [v0]
  refine ⟨?_,fun v => opt v tree,⟨(compare critical).mpr (fun _ h => le_max' _ _ h),?_⟩⟩
  · intro a
    have id (l : List ℝ) (m : ℝ) : (l.map (fun y => (y-a)^2)).sum=(l.map (fun y => (y-m)^2)).sum+
        2*(m-a)*l.sum+(l.length:ℝ)*(a^2-m^2) := by
      induction l with
      | nil => simp
      | cons y l ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]; ring
    rw [show loss tree a=_ from id (ys tree) (mean tree)]; change _=loss tree (mean tree)+_
    have eq : mean tree*(ys tree).length=(ys tree).sum :=
      div_mul_cancel₀ _ (by exact_mod_cast (len tree).ne')
    dsimp only [loss]; linear_combination (2*(a-mean tree))*eq
  · intro v h; exact (compare v).mp h critical (max'_mem ..)

end MathlibExt.Statistics
