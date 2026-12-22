/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Interior distance probes for an unknown tape origin -/

@[expose] public section
namespace RangeProbe
open Finset

/-- **A probe reads the unsigned distance from the unknown cell to its interior site.**
A segment with $n$ interior sites has $n+2$ possible head positions.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
addressed cells and unit head moves. This readout is local. Defined here. -/
def report {n m : Nat} (p : Fin m → Fin n) (x : Fin (n + 2)) (i : Fin m) :=
  ((x.val : Int)-(p i).val-1).natAbs

/-- **Robust localization means no corrupted report is consistent with two different origins.**
At most the specified number of individual probe results can be replaced arbitrarily.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
tape coordinates. The corruption model is local. Defined here. -/
def Robust {n m : Nat} (p : Fin m → Fin n) (e : Nat) := ∀ x y (v : Fin m → Nat),
  (univ.filter (fun i => report p x i≠v i)).card ≤ e →
  (univ.filter (fun i => report p y i≠v i)).card ≤ e → x=y

/-- **A probe placement is robust exactly when no one interior site absorbs too many probes.**
Assume at least one interior site. Distinct origins agree only at their common midpoint.
Each interior site actually
occurs as the midpoint of two neighboring origins at distance two. A multiplicity
cap $c$ permits exactly the budgets up to $nc$; balanced allocation therefore gives
a sharp feasibility test even when arbitrary repetitions are permitted.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed tape positions. The optimal placement test is local. Proved here. -/
theorem placement (n m e : Nat) (sites : 0 < n) :
    (∀ p : Fin m → Fin n,Robust p e ↔ ∀ a,2*e+(univ.filter (fun i => p i=a)).card < m) ∧
      ((∃ p : Fin m → Fin n,Robust p e) ↔ ∃ c : Nat,m ≤ n*c ∧ 2*e+c < m) := by
  classical
  have dist (p : Fin m → Fin n) (x y : Fin (n+2)) (ne : x≠y) i :
      report p x i=report p y i ↔ x.val+y.val=2*((p i).val+1) := by
    rw [report,report,Int.natAbs_eq_natAbs_iff]; have z : x.val≠y.val := fun h => ne (Fin.ext h)
    omega
  have decode (p : Fin m → Fin n) : Robust p e ↔ ∀ x y : Fin (n+2),x≠y →
      2*e < (univ.filter (fun i => report p x i≠report p y i)).card := by
    constructor
    · intro ok x y ne; by_contra! small
      let S := univ.filter (fun i => report p x i≠report p y i)
      obtain ⟨T,sub,size⟩ := exists_subset_card_eq (s:=S) (Nat.min_le_right e S.card)
      let v (i) := if i ∈ T then report p y i else report p x i
      apply ne (ok x y v ?_ ?_)
      · exact (card_le_card (show univ.filter (fun i => report p x i≠v i) ⊆ T by
          intro i im; by_contra no; exact (mem_filter.mp im).2 (by simp [v,no]))).trans (by omega)
      · have bound := card_le_card (show univ.filter (fun i => report p y i≠v i) ⊆ S \ T by
          intro i im; have diff := (mem_filter.mp im).2; by_cases inside : i ∈ T
          · simp [v,inside] at diff
          · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by
              simpa [v,inside,ne_comm] using diff⟩,inside⟩)
        rw [card_sdiff_of_subset sub] at bound; change S.card ≤ _ at small; omega
    · intro law x y v l r; by_contra ne
      have sub : univ.filter (fun i => report p x i≠report p y i) ⊆
          univ.filter (fun i => report p x i≠v i) ∪ univ.filter (fun i => report p y i≠v i) := by
        intro i im; simp only [mem_union,mem_filter,mem_univ,true_and] at *; grind
      have bound := (card_le_card sub).trans (card_union_le _ _); have := law x y ne; omega
  have law (p : Fin m → Fin n) : Robust p e ↔ ∀ a,2*e+(univ.filter (fun i => p i=a)).card < m := by
    rw [decode]; constructor
    · intro h a; let x : Fin (n+2) := ⟨a.val,by omega⟩; let y : Fin (n+2) := ⟨a.val+2,by omega⟩
      have ne : x≠y := fun eq => by have := congrArg Fin.val eq; dsimp [x,y] at this; omega
      have eq : univ.filter (fun i => report p x i≠report p y i)=
          (univ.filter (fun i => p i=a))ᶜ := by
        ext i; simp only [mem_filter,mem_univ,true_and,mem_compl,ne_eq,dist p x y ne,Fin.ext_iff]
        dsimp [x,y]; omega
      have bound := h x y ne; rw [eq,card_compl,Fintype.card_fin] at bound
      have := card_le_univ (univ.filter (fun i => p i=a)); simp at this; omega
    · intro cap x y ne
      by_cases exists' : ∃ a : Fin n,x.val+y.val=2*(a.val+1)
      · obtain ⟨a,eq⟩ := exists'
        have set : univ.filter (fun i => report p x i≠report p y i)=
          (univ.filter (fun i => p i=a))ᶜ := by
          ext i; simp only [mem_filter,mem_univ,true_and,mem_compl,ne_eq,dist p x y ne,Fin.ext_iff]
          omega
        rw [set,card_compl,Fintype.card_fin]; have := cap a; omega
      · have eq : univ.filter (fun i => report p x i≠report p y i)=univ := by
          apply eq_univ_of_forall; intro i
          exact mem_filter.mpr ⟨mem_univ _,fun same => exists' ⟨p i,(dist p x y ne i).1 same⟩⟩
        rw [eq,card_univ,Fintype.card_fin]
        by_cases mpos : 0 < m
        · have h := cap (p ⟨0,mpos⟩); omega
        · have h := cap (⟨0,by omega⟩ : Fin n); omega
  refine ⟨law,?_⟩; constructor
  · rintro ⟨p,h⟩; have cap := (law p).1 h
    let c := m-(2*e+1)
    have sum := card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=p) (fun _ _ => mem_univ _)
    have le : ∀ a : Fin n,(univ.filter (fun i => p i=a)).card ≤ c := fun a => by
      have := cap a; dsimp [c]; omega
    have total := sum_le_sum (s:=univ) (fun a _ => le a)
    simp only [card_univ,Fintype.card_fin] at sum
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
    have strict := cap (⟨0,by omega⟩ : Fin n)
    exact ⟨c,by rw [sum]; exact total,by dsimp [c]; omega⟩
  · rintro ⟨c,size,room⟩
    let emb : Fin m ↪ Fin n × Fin c :=
      (Fin.castLEEmb (by simpa using size : m ≤ Fintype.card (Fin n × Fin c))).trans
      (Fintype.equivFin (Fin n × Fin c)).symm.toEmbedding
    let p := fun i => (emb i).1
    refine ⟨p,(law p).2 (fun a => ?_)⟩
    have cap := card_le_card_of_injOn (s:=univ.filter (fun i => p i=a)) (t:=univ)
      (fun i => (emb i).2) (fun _ _ => mem_univ _) (by
        intro i im j jm eq; apply emb.injective
        exact Prod.ext ((mem_filter.mp im).2.trans (mem_filter.mp jm).2.symm) eq)
    simp only [card_univ,Fintype.card_fin] at cap; omega

end RangeProbe
