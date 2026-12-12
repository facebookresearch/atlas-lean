/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private def threeKey {I : Type*} (a b c : I → ℤ) (i j : I) : Prop :=
  a i<a j ∨ (a i=a j ∧ (b i<b j ∨ (b i=b j ∧ c i<c j)))

open Classical in
/-- **Sharp weighted discordance bounds over strict refinements of two tied rankings.**
A pair is forced to disagree if its two observed score comparisons are strictly opposite.
It can disagree if the records differ and their two comparisons are not strictly concordant.
There are two explicit pairs of strict total orders: one realizes all forced disagreements
and no others, the other realizes all possible disagreements at once. Thus they attain
the sharp endpoints for every nonnegative table of pair weights, even with zero weights.
Endpoint equality requires exactly the corresponding decisions on positive-weight pairs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.10, p. 26, measures disagreement of sign-valued cube
functions under uniform inputs. The sharp range endpoints for weighted pair disagreements of two
ordinal tables under simultaneous tie breaking is proved here. -/
theorem tied_kendall_extremes (n : ℕ) (x y : Fin n → ℤ) :
    let fine := fun (R : Fin n → Fin n → Prop) (f : Fin n → ℤ) => (∀ i,¬R i i) ∧
      (∀ i j k,R i j → R j k → R i k) ∧ (∀ i j,i≠j → R i j ∨ R j i) ∧
      (∀ i j,f i<f j → R i j)
    let D := fun (R S : Fin n → Fin n → Prop) i j => (R i j ∧ S j i) ∨ (R j i ∧ S i j)
    let lo := fun i j => (x i<x j ∧ y j<y i) ∨ (x j<x i ∧ y i<y j)
    let hi := fun i j => i≠j ∧ ¬((x i<x j ∧ y i<y j) ∨ (x j<x i ∧ y j<y i))
    let count := fun (w : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Prop) =>
      ∑ i,∑ j,if A i j then w i j else 0
    ∃ R S T U,fine R x ∧ fine S y ∧ fine T x ∧ fine U y ∧ D R S=lo ∧ D T U=hi ∧
      ∀ A B,fine A x → fine B y → ∀ w,(∀ i j,0≤w i j) →
        count w lo≤count w (D A B) ∧ count w (D A B)≤count w hi ∧
        (count w lo=count w (D A B) ↔ ∀ i j,0<w i j → D A B i j → lo i j) ∧
        (count w (D A B)=count w hi ↔ ∀ i j,0<w i j → hi i j → D A B i j) := by
  classical
  intro fine D lo hi count
  let idx := fun i : Fin n => (i.val:ℤ)
  have inj : Function.Injective idx := by
    intro i j h; dsimp only [idx] at h; exact Fin.ext (by exact_mod_cast h)
  have ord a b c (injc : Function.Injective c) : fine (threeKey a b c) a := by
    refine ⟨fun i => ?_,fun i j k => ?_,fun i j ne => ?_,fun i j h => Or.inl h⟩
    · simp [threeKey]
    · dsimp only [threeKey]; omega
    · have h : c i≠c j := fun e => ne (injc e); dsimp only [threeKey]; omega
  let R := threeKey x y idx; let S := threeKey y x idx
  let T := threeKey x (fun i => -y i) idx; let U := threeKey y (fun i => -x i) (fun i => -idx i)
  refine ⟨R,S,T,U,ord _ _ _ inj,ord _ _ _ inj,ord _ _ _ inj,
    ord _ _ _ (fun i j e => inj (neg_inj.mp e)),?_,?_,?_⟩
  · funext i j; apply propext; dsimp only [D,R,S,lo,threeKey]; omega
  · funext i j; apply propext; by_cases eq : i=j; · subst j; simp [D,T,U,hi,threeKey]
    have ne : idx i≠idx j := fun e => eq (inj e); dsimp only [D,T,U,hi,threeKey]; omega
  · intro A B ha hb w pw
    have chain i j : (lo i j → D A B i j) ∧ (D A B i j → hi i j) := by
      have anti (E : Fin n → Fin n → Prop) f (h : fine E f) i j : E i j → ¬E j i :=
        fun a b => h.1 i (h.2.1 i j i a b)
      refine ⟨?_,?_⟩
      · rintro (⟨a,b⟩|⟨a,b⟩); · exact .inl ⟨ha.2.2.2 _ _ a,hb.2.2.2 _ _ b⟩
        exact .inr ⟨ha.2.2.2 _ _ a,hb.2.2.2 _ _ b⟩
      · intro d; refine ⟨fun eq => ?_,?_⟩
        · subst j; rcases d with ⟨a,_⟩|⟨a,_⟩ <;> exact ha.1 _ a
        · rcases d with ⟨a,b⟩|⟨a,b⟩ <;> rintro (⟨p,q⟩|⟨p,q⟩)
          · exact anti _ _ hb _ _ b (hb.2.2.2 _ _ q)
          · exact anti _ _ ha _ _ a (ha.2.2.2 _ _ p)
          · exact anti _ _ ha _ _ a (ha.2.2.2 _ _ p)
          · exact anti _ _ hb _ _ b (hb.2.2.2 _ _ q)
    have compare (L H : Fin n → Fin n → Prop) (sub : ∀ i j,L i j → H i j) :
        count w L≤count w H ∧ (count w L=count w H ↔ ∀ i j,0<w i j → H i j → L i j) := by
      let f := fun i j => if L i j then w i j else 0
      let g := fun i j => if H i j then w i j else 0
      have le i j : f i j≤g i j := by dsimp only [f,g]; split_ifs <;> grind [sub i j,pw i j]
      have rows i := sum_le_sum (s := univ) (fun j _ => le i j)
      refine ⟨sum_le_sum (fun i _ => rows i),⟨?_,?_⟩⟩
      · intro eq i j pos hit
        have row := (sum_eq_sum_iff_of_le (fun i _ => rows i)).mp eq i (mem_univ i)
        have cell := (sum_eq_sum_iff_of_le (fun j _ => le i j)).mp row j (mem_univ j)
        by_contra no; simp only [f,g,ite_eq_right no,ite_eq_left hit] at cell; linarith
      · intro eq; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
        by_cases z : w i j=0; · simp [z]
        have h := eq i j ((pw i j).lt_of_ne (Ne.symm z)); by_cases hit : H i j
        · simp [hit,h hit]
        · have no : ¬L i j := fun l => hit (sub i j l)
          rw [ite_eq_right hit,ite_eq_right no]
    have a := compare lo _ (fun i j => (chain i j).1)
    have b := compare _ hi (fun i j => (chain i j).2)
    exact ⟨a.1,b.1,a.2,b.2⟩

end MathlibExt.Probability
