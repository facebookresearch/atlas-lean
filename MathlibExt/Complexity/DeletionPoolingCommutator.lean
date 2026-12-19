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
open Finset Set
open scoped BigOperators

/-- **When deleting one label commutes with pooling two positive finite laws.**
On at least three labels take two strictly positive probability laws and an interior
mixing weight. Compare pooling after each law is conditioned to avoid one label with
conditioning the pooled law to avoid it. The two readings coincide at every remaining
label precisely if the removed masses agree or the remaining masses are proportional.
Among labels whose masses differ, at most one deletion can be invisible in this sense.
In particular all single-label deletions are invisible exactly when the laws coincide.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces positive laws on finite spaces. The
single-label deletion test for mixtures of normalized choice weights is proved here. -/
theorem deletion_pooling_commutator {I : Type*} [Fintype I] (p q : I → ℝ)
    (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i) (sp : (∑ i, p i) = 1) (sq : (∑ i, q i) = 1)
    (n : 3 ≤ Fintype.card I) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    let m := fun i => t*p i+(1-t)*q i
    let A := fun k i => m i/(1-m k)
    let B := fun k i => t*(p i/(1-p k))+(1-t)*(q i/(1-q k))
    let ok := fun k => ∀ i,i≠k → A k i=B k i
    (∀ k i,(A k i-B k i)*(1-m k)=t*(1-t)*(q k-p k)*(p i/(1-p k)-q i/(1-q k))) ∧
      (∀ k,ok k ↔ p k=q k ∨ ∃ a>0,∀ i,i≠k → q i=a*p i) ∧
      (∀ k l,k≠l → p k≠q k → p l≠q l → ok k → ¬ok l) ∧ ((∀ k,ok k) ↔ p=q) := by
  classical
  intro m A B ok
  have rest (w : I → ℝ) (pw : ∀ i,0<w i) (sw : (∑ i,w i)=1) k :
      0<1-w k ∧ (∑ i∈univ.erase k,w i)=1-w k := by
    have e := sum_erase_add univ w (mem_univ k); rw [sw] at e
    have card := card_erase_add_one (mem_univ k); rw [card_univ] at card
    have h := sum_pos (fun i (_ : i∈univ.erase k) => pw i) (card_pos.mp (by omega))
    exact ⟨by linarith only [e,h],by linarith only [e]⟩
  have P := rest p pp sp; have Q := rest q pq sq; have s := sub_pos.mpr ht.2
  have M k : 0<1-m k := by
    have a := mul_pos ht.1 (P k).1; have b := mul_pos s (Q k).1
    dsimp only [m]; nlinarith only [a,b]
  have id k i : (A k i-B k i)*(1-m k)=t*(1-t)*(q k-p k)*(p i/(1-p k)-q i/(1-q k)) := by
    dsimp only [A,B]; rw [sub_mul,div_mul_cancel₀ _ (M k).ne']; dsimp only [m]
    field_simp [(P k).1.ne',(Q k).1.ne']; ring
  have iff' k : ok k ↔ p k=q k ∨ ∃ a>0,∀ i,i≠k → q i=a*p i := by
    by_cases same : p k=q k
    · simp only [same,true_or,iff_true]; intro i _; apply sub_eq_zero.mp
      apply (mul_eq_zero.mp ?_).resolve_right (M k).ne'; rw [id,same,sub_self,mul_zero,zero_mul]
    · simp only [same,false_or]; constructor
      · intro h; refine ⟨(1-q k)/(1-p k),div_pos (Q k).1 (P k).1,?_⟩; intro i ne
        have e := id k i; rw [h i ne,sub_self,zero_mul] at e
        have nz := mul_ne_zero (mul_ne_zero ht.1.ne' s.ne') (sub_ne_zero.mpr (Ne.symm same))
        have diff := (mul_eq_zero.mp e.symm).resolve_left nz
        have v := (div_eq_div_iff (P k).1.ne' (Q k).1.ne').mp (sub_eq_zero.mp diff)
        field_simp [(P k).1.ne']; linarith only [v]
      · rintro ⟨a,pa,ha⟩ i ne
        have sum : 1-q k=a*(1-p k) := by
          rw [←(P k).2,←(Q k).2,mul_sum]
          exact sum_congr rfl (fun i hi => ha i (ne_of_mem_erase hi))
        have d : p i/(1-p k)=q i/(1-q k) := by rw [sum,ha i ne]; field_simp [pa.ne',(P k).1.ne']
        apply sub_eq_zero.mp; apply (mul_eq_zero.mp ?_).resolve_right (M k).ne'
        rw [id,d,sub_self,mul_zero]
  have pair k l (ne : k≠l) (pk : p k≠q k) (pl : p l≠q l) (hk : ok k) (hl : ok l) : False := by
    obtain ⟨a,_,ha⟩ := ((iff' k).mp hk).resolve_left pk
    obtain ⟨b,_,hb⟩ := ((iff' l).mp hl).resolve_left pl
    have out : ∃ j : I,j≠k ∧ j≠l := by
      by_contra! no; have sub : Finset.univ ⊆ ({k,l}:Finset I) := by
        intro j _; by_cases e : j=k
        · simp [e]
        · simp [no j e]
      have z := (Finset.card_le_card sub).trans card_le_two; rw [card_univ] at z; omega
    obtain ⟨j,jk,jl⟩ := out
    have eq : a=b :=  mul_right_cancel₀ (pp j).ne' ((ha j jk).symm.trans (hb j jl)); subst b
    have all i : q i=a*p i := by by_cases e : i=k; · exact hb i (e ▸ ne)
                                 exact ha i e
    have z := sq; simp_rw [all,←mul_sum,sp,mul_one] at z; exact pk (by rw [all,z,one_mul])
  refine ⟨id,iff',pair,⟨?_,fun eq k => (iff' k).mpr (Or.inl (congrFun eq k))⟩⟩
  intro all; by_contra ne; obtain ⟨k,dif⟩ := Function.ne_iff.mp ne
  have other : ∃ l,l≠k ∧ p l≠q l := by
    by_contra! only
    have e := sum_congr (s₁ := univ.erase k) rfl (fun i hi => only i (ne_of_mem_erase hi))
    rw [(P k).2,(Q k).2] at e; exact dif (by linarith only [e])
  obtain ⟨l,lk,dl⟩ := other; exact pair k l lk.symm dif dl (all _) (all _)

end MathlibExt.Probability
