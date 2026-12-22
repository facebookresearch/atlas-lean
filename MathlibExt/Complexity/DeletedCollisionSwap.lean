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

private theorem twoSiteSum {I : Type*} [Fintype I] (i j : I) (ne : i ≠ j)
    (u v : I → ℝ) (off : ∀ k, k ≠ i → k ≠ j → u k = v k) (eq : ∑ k, u k = ∑ k, v k) :
    u i+u j=v i+v j := by
  classical
  have zero : ∑ k,(u k-v k)=0 := by rw [sum_sub_distrib,eq,sub_self]
  have keep : (∑ k∈({i,j}:Finset I),(u k-v k))=∑ k,(u k-v k) := by
    apply sum_subset (subset_univ _); intro k _ hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    exact sub_eq_zero.mpr (off k hk.1 hk.2)
  rw [←keep] at zero; simp [ne] at zero; linarith only [zero]

/-- **A delete-one collision deck loses at most a transposition of the heavy labels.**
Observe the original collision probability and, for each named atom, the collision
of two independent draws conditioned to avoid that atom. Each proposed law has at
most one mass above the original collision. Only its nominated heavy site can change
places with the rival's. Such a transposition is invisible exactly when the two
deleted-site readings tie. Other sites may have equal masses.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, asks for a collision formula for a cube
density. The one-heavy-label deletion ambiguity is proved here. -/
theorem deleted_collision_swap {n : ℕ} (p q : Fin (n + 4) → ℝ) (i j : Fin (n + 4))
    (hp : ∀ k, p k ∈ Ioo (0 : ℝ) 1) (hq : ∀ k, q k ∈ Ioo (0 : ℝ) 1)
    (unitP : ∑ k, p k = 1) (unitQ : ∑ k, q k = 1)
    (collision : ∑ k, (p k) ^ 2 = ∑ k, (q k) ^ 2) :
    let S := ∑ k,(p k)^2; let read := fun x : ℝ => (S-x^2)/(1-x)^2
    (∀ k,k≠i → p k≤S) → (∀ k,k≠j → q k≤S) →
      ((∀ k,read (p k)=read (q k)) ↔ q=p ∨
        (q=p ∘ Equiv.swap i j ∧ read (p i)=read (p j))) := by
  classical
  intro S read one two; have mass := unitP.trans unitQ.symm
  have lt x y (l : x<y) (h : y≤S) (px : x<1) (py : y<1) : read x<read y := by
    apply (div_lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr px)) (sq_pos_of_pos (sub_pos.mpr py))).mpr
    have t := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (l.trans_le h)) (sub_pos.mpr py))
      (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr px.le))
    nlinarith only [mul_pos (sub_pos.mpr l) t]
  constructor
  · intro data
    have off k (ik : k≠i) (jk : k≠j) : p k=q k := by
      rcases lt_trichotomy (p k) (q k) with l|e|r
      · exact False.elim ((lt _ _ l (two _ jk) (hp _).2 (hq _).2).ne (data _))
      · exact e
      · exact False.elim ((lt _ _ r (one _ ik) (hq _).2 (hp _).2).ne (data _).symm)
    by_cases e : i=j
    · subst j; left; funext k; by_cases same : k=i
      · subst k; have z : ∑ k,(q k-p k)=0 := by rw [sum_sub_distrib,mass,sub_self]
        rw [sum_eq_single i] at z
        · exact sub_eq_zero.mp z
        · intro k _ ne; rw [off k ne ne,sub_self]
        · simp
      · exact (off k same same).symm
    · have sum := twoSiteSum i j e p q off mass
      have sq := twoSiteSum i j e (fun k => (p k)^2) (fun k => (q k)^2)
        (fun k a b => by rw [off k a b]) collision
      have root : (q i-p i)*(q i-p j)=0 := by
        linear_combination ((p i+p j-q i+q j)*sum-sq)/2
      rcases mul_eq_zero.mp root with x|x
      · left; funext k; by_cases a : k=i
        · subst k; exact sub_eq_zero.mp x
        · by_cases b : k=j
          · subst k; linarith only [x,sum]
          · exact (off _ a b).symm
      · right; refine ⟨?_,by simpa only [sub_eq_zero.mp x] using data i⟩; funext k
        by_cases a : k=i
        · subst k; simpa using sub_eq_zero.mp x
        · by_cases b : k=j
          · subst k; simp; linarith only [x,sum]
          · simpa [Equiv.swap_apply_of_ne_of_ne a b] using (off k a b).symm
  · rintro (rfl|⟨rfl,tie⟩) k
    · rfl
    · by_cases a : k=i
      · subst k; simpa using tie
      · by_cases b : k=j
        · subst k; simpa using tie.symm
        · simp [Equiv.swap_apply_of_ne_of_ne a b]

end MathlibExt.Probability
