/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.AnonymousMarkovPathPrefixExtractionOnOneReader
meta import CSLibExt.Algorithms.Lean.Probability.AnonymousMarkovPathPrefixExtractionOnOneReader

import Mathlib.Tactic
open AnonymousPaths Finset
namespace AnonymousPathExamples
private abbrev W := List (Fin 3)
private def mateWord (w : W) := w.map (Equiv.swap 1 2)
private theorem cancel (w : W) : mateWord (mateWord w)=w := by
  simp [mateWord,List.map_map,Function.comp_def]
private theorem evenSet {A : Type*} [DecidableEq A] (F : A → A) (inv : ∀ a,F (F a)=a)
    (s : Finset A) (stable : ∀ x∈s,F x∈s) (free : ∀ x∈s,F x≠x) : 2 ∣ s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty:s=∅; · simp [empty]
    obtain ⟨u,hu⟩:=nonempty_iff_ne_empty.mpr empty
    have v:=stable _ hu; have ne:=free _ hu; let t:=(s.erase u).erase (F u)
    have sub : t⊂s := (erase_subset ..).trans_ssubset (erase_ssubset hu)
    have pair:=ih t sub (fun x hx => by
      obtain ⟨na,nb,mem⟩:=show x≠F u ∧ x≠u ∧ x∈s by simpa [t] using hx
      simp only [t,mem_erase]; exact ⟨fun eq => nb (by simpa [inv] using congrArg F eq),
        fun eq => na (by simpa [inv] using congrArg F eq),stable x mem⟩)
      (fun x hx => free x (sub.subset hx))
    have c:=card_erase_add_one (mem_erase.mpr ⟨ne,v⟩); have d:=card_erase_add_one hu
    dsimp [t] at pair; omega
private theorem countLaw (s : Finset W) (f : W → ℤ) (bits : ∀ w,f w∈({-1,0,1}:Finset ℤ))
    (fair : ∑ w ∈ s,f w=0) :
    (s.filter (fun w => f w=0)).card+2*(s.filter (fun w => f w=1)).card=s.card := by
  have one w : (if f w=0 then (1:ℤ) else 0)+2*(if f w=1 then 1 else 0)=1+f w := by
    have h:=bits w; simp only [mem_insert,mem_singleton] at h; rcases h with h|h|h <;> simp [h]
  have h:=sum_congr (s₁:=s) rfl (fun w _ => one w)
  simp only [sum_add_distrib,←mul_sum,sum_boole,sum_const,nsmul_eq_mul,mul_one,fair,add_zero] at h
  exact_mod_cast h
private theorem levelSpec (w : W) (n : ℕ) : w∈level n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [level]
  | succ n ih =>
    simp only [level,mem_image,mem_product,mem_univ,and_true,Prod.exists,ih]; constructor
    · rintro ⟨v,x,h,rfl⟩; simp [h]
    · intro h; cases w using List.reverseRecOn with
      | nil => simp at h
      | append_singleton w x _ => exact ⟨w,x,by simpa using h,rfl⟩

-- For the reader's single-unresolved-orbit property, test optimality against every other
-- fair anonymous score, not just an extension of the same already released bits.
private theorem optimal (n : ℕ) (t : (Fin 3 × Fin 3) → ℕ) (f g : W → ℤ)
    (one : ∀ w,f w∈({-1,0,1}:Finset ℤ)) (two : ∀ w,g w∈({-1,0,1}:Finset ℤ))
    (anon : ∀ w,f (mateWord w)=f w) (other : ∀ w,g (mateWord w)=g w) :
    let s:=(level n).filter (fun w => census w=t)
    (∑ w ∈ s,f w)=0 → (∑ w ∈ s,g w)=0 →
    (∀ u∈s,∀ v∈s,f u=0 → f v=0 → v=u ∨ v=mateWord u) →
    (s.filter (fun w => f w=0)).card ≤ (s.filter (fun w => g w=0)).card := by
  intro s ff gg split
  let Z:=s.filter (fun w => f w=0)
  have c:=countLaw s f one ff; have d:=countLaw s g two gg
  change Z.card ≤ _; by_contra! bad
  have large : 1 < Z.card := by dsimp [Z] at *; omega
  obtain ⟨u,hu,v,hv,neq⟩:=one_lt_card.mp large
  obtain ⟨us,uz⟩:=mem_filter.mp hu; obtain ⟨vs,vz⟩:=mem_filter.mp hv
  have sw : v=mateWord u := (split u us v vs uz vz).resolve_left neq.symm
  have cap : Z.card ≤ 2 := (card_le_card (show Z ⊆ {u,mateWord u} by
    intro w m; simpa using split u us w (mem_filter.mp m).1 uz
      (mem_filter.mp m).2)).trans card_le_two
  have usT:= (mem_filter.mp us).2; have vsT:= (mem_filter.mp vs).2
  have mates (w) (ws : w∈s) : mateWord w≠w ∧ mateWord w∈s := by
    obtain ⟨wn,wt⟩:=mem_filter.mp ws
    have same : census (mateWord u)=t := sw ▸ vsT
    have free : mateWord w≠w := by
      by_cases eq:w=u; · subst w; exact sw ▸ neq.symm
      exact (twinsInType (wt.trans usT.symm) eq).1
    refine ⟨free,mem_filter.mpr ⟨(levelSpec ..).mpr
      (by simpa [mateWord] using (levelSpec ..).mp wn),?_⟩⟩
    by_cases eq:w=u; · simpa [eq] using same
    exact (twinsInType (wt.trans usT.symm) eq).2.2.trans same
  have even (h : W → ℤ) (inv : ∀ w,h (mateWord w)=h w) : 2 ∣ (s.filter (fun w => h w=1)).card :=
    evenSet mateWord cancel _ (fun w m => mem_filter.mpr ⟨(mates w (mem_filter.mp m).1).2,
      (inv w).trans (mem_filter.mp m).2⟩) (fun w m => (mates w (mem_filter.mp m).1).1)
  have ef:=even f anon; have eg:=even g other; change Z.card+_=s.card at c; omega

private def a : W := [1,0,2,0]
private def b : W := [2,0,1,0]
example : census a=census b ∧ mateWord a=b ∧
    ((level 4).filter (fun w => census w=census a))={a,b} := by
  decide +kernel

-- The named score splits the two equal-probability excursions, but an anonymous fair
-- reader cannot expose a bit on either: the whole census consists of this one orbit.
example (f : W → ℤ) (anon : ∀ w,f (mateWord w)=f w)
    (fair : ∀ K : Fin 3 × Fin 3 → ℚ, (∀ e,0 < K e) → (∀ i,∑ j,K (i,j)=1) →
      ∑ w ∈ level 4,(f w:ℚ)*∏ e,K e^(census w e)=0) : f a=0 ∧ f b=0 := by
  have h:=separates 4 (level 4) (fun w m => (levelSpec ..).mp m) f fair (census a)
    (mem_image_of_mem census ((levelSpec ..).mpr (by decide : a.length=4)))
  rw [show ((level 4).filter (fun w => census w=census a))={a,b} by decide +kernel] at h
  have eq:=anon a; change f b=f a at eq; simp [show a≠b by decide] at h; omega

end AnonymousPathExamples
