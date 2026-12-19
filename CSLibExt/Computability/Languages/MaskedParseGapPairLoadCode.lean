/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Decoding ordered forks with missing routing loads -/

@[expose] public section
namespace GapLoad
open Finset

/-- **An ordered fork charges the highest-priority gap between the two leaves.**
Gaps in a finite ordered leaf row name the separating forks. A pair of distinct
leaves spans a nonempty interval of gap indices, including both endpoints.
The routed gap must be strictly higher in priority than every other gap in
that interval. Ties away from its winner do not matter. Empty intervals do
not encode any leaf pair.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary parses. The gap-routing meter is local. Defined here. -/
def routes {n : Nat} (h : Fin n → Nat) (f : Fin n × Fin n → Fin n) :=
  ∀ p, p.1 ≤ p.2 → p.1 ≤ f p ∧ f p ≤ p.2 ∧ ∀ j, p.1 ≤ j → j ≤ p.2 → j ≠ f p → h j < h (f p)

private def box (n a b : Nat) : Finset (Fin n × Fin n) :=
  univ.filter (fun p => a ≤ p.1.val ∧ p.1 ≤ p.2 ∧ p.2.val < b)

/-- **The load counts positive demands routed to one named gap.**
Each nonempty gap interval in the finite word supplies one integral demand,
which can depend on both leaf endpoints. The reported load adds those demands
for which the separating fork is this gap. Zero demands are allowed in the
meter but not in the reconstruction result.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
ordered yields. The weighted split loads are local. Defined here. -/
def load {n : Nat} (w : Fin n × Fin n → Nat) (f : Fin n × Fin n → Fin n) (j : Fin n) :=
  ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n => p.1≤p.2)), if f p=j then w p else 0

private theorem inside {n a b : Nat} {p : Fin n × Fin n} :
    p ∈ box n a b ↔ a ≤ p.1.val ∧ p.1 ≤ p.2 ∧ p.2.val < b := by simp [box]

private theorem crown {n : Nat} {h : Fin n → Nat} {f : Fin n × Fin n → Fin n} (ok : routes h f)
    {q p : Fin n × Fin n} (qo : q.1 ≤ q.2) (po : p.1 ≤ p.2) (l : q.1 ≤ p.1) (r : p.2 ≤ q.2)
    (x : p.1 ≤ f q) (y : f q ≤ p.2) : f p=f q := by
  by_contra ne; have v:=ok p po; have t:=ok q qo
  have a:=t.2.2 _ (l.trans v.1) (v.2.1.trans r) ne
  exact a.asymm (v.2.2 _ x y (Ne.symm ne))

/-- **Visible loads and the split order on erased gaps determine every routed pair.**
All distinct leaf pairs in the finite ordered row carry strictly positive
integer demands, shared by the two proposed priority parses. Observe the
load at every gap outside a specified erased set. For each nonempty interval
where an erased gap wins in both proposals, their erased winners must agree;
in particular this holds if the priority orders restricted to the erased gaps
have the same maximum on every contiguous subrow of erased indices. Under
these conditions both parses give the very same fork for every pair of leaves,
not just the same multiset of hidden loads. No gap needs to remain visible.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered parses. The masked weighted-load reconstruction is local. Proved here. -/
theorem decode {n : Nat} (h H : Fin n → Nat) (f g : Fin n × Fin n → Fin n)
    (old : routes h f) (new : routes H g) (w : Fin n × Fin n → Nat)
    (positive : ∀ p : Fin n × Fin n, p.1 ≤ p.2 → 0 < w p) (E : Finset (Fin n))
    (vis : ∀ i ∉ E, load w f i = load w g i)
    (hint : ∀ p : Fin n × Fin n, p.1 ≤ p.2 → f p ∈ E → g p ∈ E → f p=g p) :
    ∀ p : Fin n × Fin n, p.1 ≤ p.2 → f p=g p := by
  classical
  let part:=fun (A : Finset (Fin n × Fin n)) (F : Fin n × Fin n → Fin n) (i : Fin n) =>
    ∑ p ∈ A,if F p=i then w p else 0
  have restrict (A B : Finset (Fin n × Fin n)) (sub : B⊆A) (F) (i : Fin n)
      (support : ∀ p ∈ A,F p=i → p ∈ B) : part B F i=part A F i := by
    apply sum_subset sub; intro p pa pb; simp [show F p≠i by intro e; exact pb (support p pa e)]
  have recover (L a b : Nat) (len : b-a=L) (bound : b≤n)
      (same : ∀ i ∉ E, a ≤ i.val → i.val < b → part (box n a b) f i=part (box n a b) g i) :
      ∀ p ∈ box n a b,f p=g p := by
    induction L using Nat.strong_induction_on generalizing a b with
    | ind L ih =>
      intro p pm; have loc:=inside.mp pm; have ab : a<b := by omega
      let q : Fin n × Fin n:=(⟨a,by omega⟩,⟨b-1,by omega⟩)
      have qo : q.1≤q.2 := by change a≤b-1; omega
      have qm : q ∈ box n a b := inside.mpr ⟨le_rfl,qo,by dsimp [q]; omega⟩
      have freeze (F : Fin n × Fin n → Fin n) (v : Fin n → Nat) (rt : routes v F)
          (s : Fin n × Fin n) (sm : s ∈ box n a b) (l : s.1 ≤ F q) (r : F q ≤ s.2) : F s=F q := by
        have k:=inside.mp sm; apply crown rt qo k.2.1 ?_ ?_ l r
        · exact k.1
        · change s.2.val≤b-1; omega
      have strict (F G : Fin n × Fin n → Fin n) (v u : Fin n → Nat)
          (fr : routes v F) (gr : routes u G) (ne : F q≠G q) :
          part (box n a b) G (F q)<part (box n a b) F (F q) := by
        apply sum_lt_sum
        · intro s sm; have k:=inside.mp sm; by_cases eq : G s=F q
          · have p:=gr s k.2.1; have fe:=freeze F v fr s sm (eq ▸ p.1) (eq ▸ p.2.1)
            simp [eq,fe]
          · simp [eq]
        · exact ⟨q,qm,by simp [Ne.symm ne,positive q qo]⟩
      have top : f q=g q := by
        by_contra ne; have v:=old q qo; have u:=new q qo
        have within (i : Fin n) (l : q.1 ≤ i) (r : i ≤ q.2) : a ≤ i.val ∧ i.val < b := by
          change a ≤ i.val at l; change i.val≤b-1 at r; omega
        by_cases x : f q ∈ E
        · by_cases y : g q ∈ E; · exact ne (hint q qo x y)
          obtain ⟨l,r⟩:=within _ u.1 u.2.1
          exact (strict g f H h new old (Ne.symm ne)).ne (same _ y l r)
        · obtain ⟨l,r⟩:=within _ v.1 v.2.1
          exact (strict f g h H old new ne).ne (same _ x l r).symm
      let k:=f q; have v:=old q qo; have kl : a≤k.val := v.1
      have kr : k.val<b := by have h : k.val≤b-1 := v.2.1; omega
      have leftSub : box n a k.val ⊆ box n a b := by
        intro s sm; have t:=inside.mp sm; exact inside.mpr ⟨t.1,t.2.1,by omega⟩
      have rightSub : box n (k.val+1) b ⊆ box n a b := by
        intro s sm; have t:=inside.mp sm; exact inside.mpr ⟨by omega,t.2⟩
      have falls (F) (v : Fin n → Nat) (rt : routes v F) (root : F q=k)
          (s : Fin n × Fin n) (sm : s ∈ box n a b) : F s<k → s.2<k := by
        intro lt; by_contra! fail; have t:=rt s (inside.mp sm).2.1
        have h:=freeze F v rt s sm (root ▸ t.1.trans lt.le) (root ▸ fail); omega
      have rises (F) (v : Fin n → Nat) (rt : routes v F) (root : F q=k)
          (s : Fin n × Fin n) (sm : s ∈ box n a b) : k<F s → k<s.1 := by
        intro lt; by_contra! fail; have t:=rt s (inside.mp sm).2.1
        have h:=freeze F v rt s sm (root ▸ fail) (root ▸ lt.le.trans t.2.1); omega
      by_cases left : p.2<k
      · refine ih (k.val-a) (by omega) a k.val rfl (by omega) ?_ p ?_
        · intro i im lo hi; rw [restrict _ _ leftSub f i ?_,restrict _ _ leftSub g i ?_]
          · exact same i im lo (by omega)
          · intro s sm e; have ps:=inside.mp sm
            exact inside.mpr ⟨ps.1,ps.2.1,falls g H new top.symm s sm (e ▸ hi)⟩
          · intro s sm e; have ps:=inside.mp sm
            exact inside.mpr ⟨ps.1,ps.2.1,falls f h old rfl s sm (e ▸ hi)⟩
        · exact inside.mpr ⟨loc.1,loc.2.1,left⟩
      · by_cases right : k<p.1
        · refine ih (b-(k.val+1)) (by omega) (k.val+1) b rfl bound ?_ p ?_
          · intro i im lo hi; rw [restrict _ _ rightSub f i ?_,restrict _ _ rightSub g i ?_]
            · exact same i im (by omega) hi
            · intro s sm e; have h:=rises g H new top.symm s sm (show k<g s by rw [e]; exact lo)
              exact inside.mpr ⟨h,(inside.mp sm).2⟩
            · intro s sm e; have h:=rises f h old rfl s sm (show k<f s by rw [e]; exact lo)
              exact inside.mpr ⟨h,(inside.mp sm).2⟩
          · exact inside.mpr ⟨right,loc.2⟩
        · have l : p.1≤k := le_of_not_gt right; have r : k≤p.2 := le_of_not_gt left
          have other:=freeze g H new p pm (top ▸ l) (top ▸ r)
          exact (freeze f h old p pm l r).trans (top.trans other.symm)
  have whole : box n 0 n=univ.filter (fun p : Fin n × Fin n => p.1≤p.2) := by
    ext p; simp [box]
  intro p po; apply recover n 0 n (by omega) le_rfl ?_ p (inside.mpr ⟨by omega,po,p.2.isLt⟩)
  intro i im _ _; rw [whole]; exact vis i im

/-- **Every hidden priority parse on a consecutive row can share the same exterior load.**
Take any priority parse on finitely many named gaps. Append a visible gap at
the left of the row, leaving all the old gaps hidden. The resulting row has
one extension realizing the original split on every interior pair and routing
every pair that reaches the first gap to that gap. For every array of natural
pair demands the one visible load is therefore independent of the proposed
hidden parse. Different interior split tables still give different extensions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary shapes. The sharp masked-row construction is local. Proved here. -/
theorem hiddenRun {n : Nat} (h : Fin n → Nat) (f : Fin n × Fin n → Fin n) (rt : routes h f) :
    ∃ H : Fin (n + 1) → Nat, ∃ F : Fin (n + 1) × Fin (n + 1) → Fin (n + 1),
      routes H F ∧ (∀ i j, F (Fin.succ i,Fin.succ j)=(f (i,j)).succ) ∧
        ∀ w, load w F 0 = ∑ p ∈ univ.filter (fun p : Fin (n+1) × Fin (n+1) => p.1=0), w p := by
  let top:=(∑ i, h i)+1
  let H : Fin (n+1) → Nat := Fin.cases top h
  let F : Fin (n+1) × Fin (n+1) → Fin (n+1) := fun p => Fin.cases 0
    (fun i => Fin.cases 0 (fun j => (f (i,j)).succ) p.2) p.1
  have low i : h i<top := by
    have t:=single_le_sum (s:=univ) (f:=h) (fun _ _ => Nat.zero_le _) (mem_univ i)
    dsimp [top]; omega
  refine ⟨H,F,?_,fun _ _ => rfl,?_⟩
  · rintro ⟨a,b⟩; induction a using Fin.cases with
    | zero =>
      intro _; refine ⟨le_rfl,Fin.zero_le _,?_⟩; intro j _ _ ne
      obtain ⟨i,rfl⟩:=Fin.exists_succ_eq.mpr ne; exact low i
    | succ a =>
      induction b using Fin.cases with
      | zero => simp
      | succ b =>
        intro l; obtain ⟨lo,hi,highest⟩:=rt (a,b) (Fin.succ_le_succ_iff.mp l)
        refine ⟨Fin.succ_le_succ_iff.mpr lo,Fin.succ_le_succ_iff.mpr hi,?_⟩; intro j lb ub ne
        induction j using Fin.cases with
        | zero => simp at lb
        | succ j => exact highest j (Fin.succ_le_succ_iff.mp lb) (Fin.succ_le_succ_iff.mp ub)
                      (fun eq => ne (congrArg Fin.succ eq))
  · intro w; dsimp [load]; rw [sum_filter,sum_filter]; apply sum_congr rfl
    rintro ⟨i,j⟩ _; induction i using Fin.cases with
    | zero => simp [F]
    | succ i => induction j using Fin.cases with
      | zero => simp
      | succ j => simp [F]

end GapLoad
