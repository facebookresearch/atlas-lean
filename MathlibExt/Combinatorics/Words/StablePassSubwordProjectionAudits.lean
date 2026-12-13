/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Stable passes for a target projection under subword audits -/

@[expose] public section
namespace PassAudit
open Finset

/-- **A stable passage repeatedly scans the original positions in increasing order.**
The nonnegative group index specifies the pass in which an occurrence is taken.
Equal groups retain their original relative order. Known comparisons between
successive occurrences of one letter may be kept as hard prerequisites.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
indexed words. This pass ranking is local. Defined here. -/
def key {n : Nat} (z : Fin n → Nat) (i : Fin n) := z i*n+i.val

/-- **A target subword needs just one plus its descent count even under priced audits.**
Fix a desired sequence of named occurrences and a family of monitored projections.
Any rival ordering that reads the target in order can be replaced by stable
passes that preserve every increasing pair preserved by the rival. Thus each
previously intact projection remains intact and the same loss budget suffices.
No smaller maximum pass index can realize that target. Pass numbering begins
at zero; a one-element target needs no split.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered positions. The support-preserving reduction is local. Proved here. -/
theorem passes {n m : Nat} (t : Nat → Fin n) (distinct : ∀ j < m, t j ≠ t (j + 1)) :
    let rises := fun p : Fin n → Nat => ∀ j<m,p (t j)<p (t (j+1))
    let drops := (range m).filter (fun j => t (j+1)<t j)
    (∀ p,rises p → ∃ z : Fin n → Nat,(∀ i,z i≤drops.card) ∧ Function.Injective (key z) ∧
      rises (key z) ∧ ∀ i j,i<j → p i<p j → key z i<key z j) ∧
      ∀ z : Fin n → Nat,rises (key z) → drops.card≤z (t m) := by
  intro rises drops
  have ahead (z : Fin n → Nat) i j (h : z i<z j) : key z i<key z j := by
    have bound:=Nat.mul_le_mul_right n (show z i+1≤z j by omega); rw [Nat.add_mul,one_mul] at bound
    dsimp [key]; have l:=i.isLt; omega
  have equal (z : Fin n → Nat) i j (h : z i=z j) : key z i<key z j ↔ i<j := by
    change _ ↔ i.val<j.val; simp [key,h]
  constructor
  · intro p ok
    let G := fun i : Fin n => drops.filter (fun j => p (t (j+1))≤p i)
    let z := fun i => (G i).card
    have sub {i j} (h : p i≤p j) : G i⊆G j := by
      intro x hit; exact mem_filter.mpr ⟨(mem_filter.mp hit).1,(mem_filter.mp hit).2.trans h⟩
    have order {i j} (h : p i<p j) (ij : i<j) : key z i<key z j := by
      rcases lt_or_eq_of_le (card_le_card (sub h.le)) with e|e
      · exact ahead _ _ _ e
      · exact (equal _ _ _ e).2 ij
    refine ⟨z,fun _ => card_le_card (filter_subset ..),?_,?_,fun _ _ ij eq => order eq ij⟩
    · intro i j eq; rcases lt_trichotomy (z i) (z j) with l|e|l
      · exact False.elim ((ahead _ _ _ l).ne eq)
      · apply Fin.ext; dsimp [key] at eq; rw [e] at eq; omega
      · exact False.elim ((ahead _ _ _ l).ne eq.symm)
    · intro j bound; have pord:=ok j bound
      rcases lt_or_gt_of_ne (distinct j bound) with l|l; · exact order pord l
      apply ahead; apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨sub pord.le,?_⟩
      intro eq
      have hit : j ∈ G (t (j+1)) := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr bound,l⟩,le_rfl⟩
      rw [←eq] at hit; exact (not_le_of_gt pord) (mem_filter.mp hit).2
  · intro z ok
    have count k (h : k≤m) : ((range k).filter (fun j => t (j+1)<t j)).card≤z (t k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have last:=ih (by omega); have step:=ok k (by omega)
        have weak : z (t k)≤z (t (k+1)) := by
          by_contra no; exact step.not_gt (ahead z _ _ (lt_of_not_ge no))
        rw [range_add_one,filter_insert]; by_cases back : t (k+1)<t k
        · have ne : z (t k)≠z (t (k+1)) := fun eq => back.not_gt ((equal _ _ _ eq).1 step)
          simp [back]; omega
        · simpa [back] using last.trans weak
    exact count m le_rfl

/-- **The stable witness attains every attainable audit budget for the requested order.**
Over a finite family of projections, each projection is charged once even if its list contains
several reversed
pairs. Extra mandatory comparisons can keep repeated letters in their original
occurrence order. No bound on the number of passes is imposed on the rival in
the forward feasibility test.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite words. The pass-bounded feasibility theorem is local. Proved here. -/
theorem budget {n m : Nat} {J : Type*} [Fintype J] (t : Nat → Fin n)
    (distinct : ∀ j < m, t j ≠ t (j + 1)) (keep : Fin n → Fin n → Prop)
    (forward : ∀ i j, keep i j → i < j) (Q : J → Finset (Fin n)) (fee : J → Nat) (B : Nat) :
    let legal := fun (p : Fin n → Nat) => (∀ j<m,p (t j)<p (t (j+1))) ∧
      ∀ i j,keep i j → p i<p j
    let seen := fun (p : Fin n → Nat) j => ∀ i ∈ Q j,∀ k ∈ Q j,i<k → p i<p k
    let bill := fun p => ∑ j,if seen p j then 0 else fee j
    (∃ p,Function.Injective p ∧ legal p ∧ bill p≤B) ↔ ∃ z : Fin n → Nat,
      (∀ i,z i≤((range m).filter (fun j => t (j+1)<t j)).card) ∧ Function.Injective (key z) ∧
        legal (key z) ∧ bill (key z)≤B := by
  intro legal seen bill; constructor
  · rintro ⟨p,_,⟨target,prior⟩,cost⟩
    obtain ⟨z,cap,inj,order,all⟩ := (passes t distinct).1 p target
    refine ⟨z,cap,inj,⟨order,fun i j e => all _ _ (forward i j e) (prior i j e)⟩,le_trans ?_ cost⟩
    apply sum_le_sum; intro j _; by_cases ok : seen p j
    · have preserved : seen (key z) j := fun i im k km e => all _ _ e (ok i im k km e)
      simp [ok,preserved]
    · simp [ok]; split_ifs <;> omega
  · rintro ⟨z,_,inj,ord,cap⟩; exact ⟨key z,inj,ord,cap⟩

end PassAudit
