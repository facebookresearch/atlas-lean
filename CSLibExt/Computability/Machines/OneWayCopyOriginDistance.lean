/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Range
import Mathlib.Tactic

/-! # Serial neighbor copies on an origin-labelled tape -/

@[expose] public section
namespace OriginSweep
open Finset

/-- **A step copies the present origin at a cell into its immediate right neighbor.**
The source cell keeps its value. A script is a list of source addresses in time order.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
linearly ordered tape cells. Defined here. -/
def write (s : Nat → Nat) (i : Nat) := Function.update s (i+1) (s i)

/-- **The radius of an origin is the farthest requested displacement from its own cell.**
An absent origin contributes zero. Only the first $n$ cells are considered.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape addresses. Defined here. -/
def radius (n : Nat) (f : Nat → Nat) (j : Nat) :=
  (range n).sup (fun i => if f i=j then i-j else 0)

/-- **A reachable provenance map has minimum copy count equal to its total origin radii.**
Start with distinct cell names $0$ through $n-1$. A final map on those cells is
reachable exactly when it is nondecreasing and never exceeds the destination index.
For each origin charge the distance to its last requested occurrence. The sum is an
attained minimum even when the cheapest script must temporarily write the wrong
origin into some intervening cells. An empty tape needs no instructions.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape addresses. The directed copying model is local. Proved here. -/
theorem shortest (n : Nat) (f : Nat → Nat) :
    let valid := fun w : List Nat => (∀ i ∈ w,i+1 < n) ∧ ∀ i < n,w.foldl write id i=f i
    let good := (∀ i < n,f i ≤ i) ∧ ∀ i < n,∀ j < n,i ≤ j → f i ≤ f j
    let charge := fun s => ∑ j ∈ range n,radius n s j
    ((∃ w,valid w) ↔ good) ∧ (good → IsLeast {k | ∃ w,valid w ∧ k=w.length} (charge f)) := by
  intro valid good charge
  have value (s : Nat → Nat) (j i) (lt : i < n) (eq : s i=j) : i-j ≤ radius n s j := by
    exact le_trans (by simp [eq]) (le_sup (f:=fun t => if s t=j then t-j else 0) (mem_range.mpr lt))
  have grow (s : Nat → Nat) (i j) (lt : i+1 < n) : radius n (write s i) j ≤
      radius n s j+(if j=s i then 1 else 0) := by
    change (range n).sup _ ≤ radius n s j+_
    rw [Finset.sup_le_iff]; intro t tm; have tn := mem_range.mp tm; by_cases e : t=i+1
    · subst t; by_cases eq : j=s i
      · subst j; have h := value s (s i) i (by omega) rfl; simp [write]; omega
      · simp [write,Ne.symm eq]
    · by_cases hit : s t=j
      · have h := value s j t tn hit; simp [write,Function.update_of_ne e,hit]; omega
      · simp [write,Function.update_of_ne e,hit]
  have invariant (w : List Nat) (le : ∀ i ∈ w,i+1 < n) : Monotone (w.foldl write id) ∧
      (∀ i,w.foldl write id i ≤ i) ∧ charge (w.foldl write id) ≤ w.length := by
    induction w using List.reverseRecOn with
    | nil =>
      have base (j) : radius n id j=0 := by
        apply Nat.eq_zero_of_le_zero; unfold radius; rw [Finset.sup_le_iff]; intro x _
        split_ifs with e; · change x=j at e; omega
        exact le_rfl
      exact ⟨monotone_id,fun _ => le_rfl,by simp [charge,base]⟩
    | append_singleton w i ih =>
      obtain ⟨mono,reg,low⟩ := ih (fun k m => le k (by simp [m])); have it := le i (by simp)
      let s := w.foldl write id; simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      have m : Monotone (write s i) := by
        intro x y xy; by_cases ex : x=i+1
        · by_cases ey : y=i+1; · rw [ex,ey]
          have v : s i ≤ s y := mono (by omega); simpa [write,ex,Function.update_of_ne ey] using v
        · by_cases ey : y=i+1
          · have v : s x ≤ s i := mono (by omega); simpa [write,ey,Function.update_of_ne ex] using v
          · simpa [write,Function.update_of_ne ex,Function.update_of_ne ey] using mono xy
      refine ⟨m,?_,?_⟩
      · intro k; by_cases e : k=i+1
        · subst k; have a := reg i; simpa [write,s] using (show w.foldl write id i ≤ i+1 by omega)
        · simpa [write,s,Function.update_of_ne e] using reg k
      · have sum := sum_le_sum (s:=range n) (fun j _ => grow s i j it)
        rw [sum_add_distrib] at sum; simp at sum; change charge (write s i) ≤ _
        simp only [List.length_append,List.length_singleton]; dsimp only [charge] at low ⊢
        dsimp only [s] at sum ⊢; split_ifs at sum <;> omega
  have sweep (s : Nat → Nat) (j k i) : (List.range' j k).foldl write s i=
      if j < i ∧ i ≤ j+k then s j else s i := by
    induction k generalizing i with
    | zero => simp
    | succ k ih => rw [List.range'_concat]
                   simp only [one_mul,List.foldl_append,List.foldl_cons,List.foldl_nil]
                   dsimp only [write]; by_cases e : i=j+k+1
                   · subst i; rw [Function.update_self]; rw [ih (j+k)]
                     split_ifs <;> first | rfl | congr 1; omega
                   · rw [Function.update_of_ne e,ih]; split_ifs <;> omega
  have construct (ok : good) : ∃ w,valid w ∧ w.length=charge f := by
    let rad := radius n f
    have ends (j) (jn : j < n) : j+rad j < n := by
      have cap : rad j ≤ n-1-j := by
        dsimp only [rad,radius]; rw [Finset.sup_le_iff]; intro x xm; have := mem_range.mp xm
        split_ifs <;> omega
      omega
    have after (j i) (h : j < f i) (it : i < n) : j+rad j < i := by
      have grow := ok.1 i it; have cap : rad j ≤ i-1-j := by
        dsimp only [rad,radius]; rw [Finset.sup_le_iff]; intro x xm; have xn := mem_range.mp xm
        split_ifs with m
        · by_contra! no; have hle : i ≤ x := by omega
          have := ok.2 i it x xn hle; omega
        · omega
      omega
    have build (k) (le : k ≤ n) : ∃ w : List Nat,(∀ t ∈ w,t+1 < n) ∧
        w.length=∑ j ∈ (range n).filter (k ≤ ·),rad j ∧
        (∀ i < k,w.foldl write id i=i) ∧ ∀ i < n,k ≤ f i → w.foldl write id i=f i := by
      induction d : n-k using Nat.strong_induction_on generalizing k with | ind d ih =>
        by_cases last : k=n
        · subst k; refine ⟨[],by simp,?_,fun _ _ => rfl,?_⟩
          · apply Eq.symm; apply sum_eq_zero; intro j jm; simp at jm; omega
          · intro i il h; have := ok.1 i il; omega
        · obtain ⟨w,legal,len,untouched,placed⟩ := ih (n-(k+1)) (by omega) (k+1) (by omega) rfl
          have kn : k < n := by omega
          have kt := ends k kn
          have eq : (range n).filter (k ≤ ·)=insert k ((range n).filter (k+1 ≤ ·)) := by
            ext; simp; omega
          refine ⟨w++List.range' k (rad k),?_,?_,?_,?_⟩
          · intro t tm; rcases List.mem_append.mp tm with m|m; · exact legal t m
            have h := List.mem_range'_1.mp m; omega
          · rw [List.length_append,List.length_range',len,eq,sum_insert (by simp),Nat.add_comm]
          · intro i small; rw [List.foldl_append,sweep]; simp [small.not_gt,untouched i (by omega)]
          · intro i il hit; rw [List.foldl_append,sweep]; rcases eq_or_lt_of_le hit with eq|hi
            · have h : i-k ≤ rad k := value f k i il eq.symm; have gi := ok.1 i il; by_cases e : i=k
              · subst i; rw [ite_eq_right (by omega),untouched k (by omega)]; exact eq
              · rw [ite_eq_left (by omega),untouched k (by omega),eq]
            · have h := after k i hi il; rw [ite_eq_right (by omega)]; exact placed i il (by omega)
    obtain ⟨w,l,len,_,done'⟩ := build 0 (by omega)
    exact ⟨w,⟨l,fun i h => done' i h (by omega)⟩,by simpa [charge,rad] using len⟩
  refine ⟨⟨?_,fun h => (construct h).imp (fun _ m => m.1)⟩,?_⟩
  · rintro ⟨w,l,e⟩; obtain ⟨m,r,_⟩ := invariant w l; constructor
    · intro i il; rw [←e i il]; exact r i
    · intro i il j jl h; rw [←e i il,←e j jl]; exact m h
  · intro h; obtain ⟨w,v,e⟩ := construct h; refine ⟨⟨w,v,e.symm⟩,?_⟩; rintro _ ⟨u,⟨l,hit⟩,rfl⟩
    have same (j) : radius n (u.foldl write id) j=radius n f j := by
      apply sup_congr rfl; intro i im; rw [hit i (mem_range.mp im)]
    simpa [charge,same] using (invariant u l).2.2

end OriginSweep
