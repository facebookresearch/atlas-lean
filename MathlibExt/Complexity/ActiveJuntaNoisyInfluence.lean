/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Every relevant bit of a small sign junta has detectable stable influence.**
Let a sign rule depend only on $k$ specified bits. At correlation $0\le r\le1$, define
stable influence at $i$ by weighting its squared Walsh coefficients at sets containing
$i$ by $r^{|S|-1}$. If changing $i$ changes any output, this influence is at least
$(r/2)^{k-1}$; if not, it is zero. In particular a nonconstant rule has a coordinate
achieving the bound. Unused positions are allowed in the specified set.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.3, p. 163, which asks for one coordinate of a nonconstant
k-junta with stable influence at least ((1−δ)/2)^(k−1)/k. The stronger bound without the divisor
k on every relevant bit and the zero-influence assertion for the remaining bits are proved here. -/
theorem active_junta_noisy_influence {n : ℕ} (J : Finset (Fin n))
    (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (dep : DependsOn f (J : Set _))
    (r : Set.Icc (0 : ℝ) 1) :
    let I := fun i => ∑ S : Finset (Fin n) with i ∈ S,
      (r : ℝ) ^ (S.card - 1) * boolFourierCoeff n f S ^ 2
    let relevant := fun i => ∃ x, f (flipCoord x i) ≠ f x
    (∀ i, (relevant i → (r / 2 : ℝ) ^ (J.card - 1) ≤ I i) ∧ (¬relevant i → I i = 0)) ∧
      ((∃ x y, f x ≠ f y) → ∃ i ∈ J, relevant i ∧ (r / 2 : ℝ) ^ (J.card - 1) ≤ I i) := by
  classical
  intro I relevant
  let c := boolFourierCoeff n f
  have van {i : Fin n} (inactive : ¬relevant i) (S : Finset (Fin n)) (hi : i∈S) : c S=0 := by
    have inv : (fun x => f (flipCoord x i))=f := by funext x; by_contra h; exact inactive ⟨x,h⟩
    have h := boolFourierCoeff_comp_flipCoord f i S; rw [inv] at h; simp only [hi,ite_true] at h
    dsimp only [c]; linarith
  have inside {i} (rel : relevant i) : i∈J := by
    by_contra ne; obtain ⟨x,h⟩ := rel; apply h; apply dep; intro j hj
    exact flipCoord_apply_of_ne x (fun eq => ne (eq ▸ hj))
  have bound (i : Fin n) (rel : relevant i) : (r/2:ℝ)^(J.card-1)≤I i := by
    obtain ⟨x,changeAt⟩ := rel; let T := J.erase i
    let B := Fintype.piFinset (fun j : Fin n => if j∈T then {x j} else univ)
    have hT : T.card=J.card-1 := card_erase_of_mem (inside ⟨x,changeAt⟩)
    have cardB : B.card=2^(n-T.card) := by
      dsimp only [B]; rw [Fintype.card_piFinset]
      simp only [apply_ite Finset.card,card_singleton,card_univ,Fintype.card_bool]
      have prodEq : (∏ j : Fin n,if j∈T then 1 else 2)=(∏ j ∈ Tᶜ,(2:ℕ)) := by
        rw [← prod_mul_prod_compl T (fun j => if j∈T then 1 else (2:ℕ))]
        simp [Finset.prod_congr rfl (fun j (hj : j∈Tᶜ) => ite_eq_right (mem_compl.mp hj))]
      rw [prodEq]; simp [card_compl]
    have incl {y : BoolCube n} (hy : y∈B) : f (flipCoord y i)≠f y := by
      have same (j) (hj : j∈J) (ne : j≠i) : y j=x j := by
        have h := Fintype.mem_piFinset.mp hy j; simpa [T,ne,hj] using h
      by_cases e : y i=x i
      · have first : f y=f x := dep fun j hj => by
          by_cases ne : j=i
          · simpa [ne] using e
          · exact same j hj ne
        have next : f (flipCoord y i)=f (flipCoord x i) := dep fun j hj => by
          by_cases ne : j=i
          · simp [ne,e]
          · simp [ne,same j hj ne]
        rwa [first,next]
      · have opp : y i= !(x i) := by cases a : y i <;> cases b : x i <;> simp_all
        have first : f y=f (flipCoord x i) := dep fun j hj => by
          by_cases ne : j=i
          · simpa [ne] using opp
          · simp [ne,same j hj ne]
        have next : f (flipCoord y i)=f x := dep fun j hj => by
          by_cases ne : j=i
          · simp [ne,opp]
          · simp [ne,same j hj ne]
        rwa [first,next,ne_comm]
    have raw : (1/2:ℝ)^T.card≤boolInfluence f i := by
      rw [boolInfluence_eq_expect_ite_ne hf,expect_eq_sum_div_two_pow,le_div_iff₀ (by positivity)]
      have size := card_le_card (show B⊆univ.filter (fun y => f (flipCoord y i)≠f y) from
        fun y hy => mem_filter.mpr ⟨mem_univ y,incl hy⟩)
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rw [cardB] at size
      have tn : T.card≤n := (card_le_univ T).trans_eq (Fintype.card_fin n)
      rw [div_pow,one_pow,one_div,mul_comm, ← pow_sub₀ _ (by norm_num : (2:ℝ)≠0) tn]
      exact_mod_cast size
    have spectral : (r:ℝ)^(J.card-1)*boolInfluence f i≤I i := by
      rw [boolInfluence_eq_sum_sq,mul_sum]; apply sum_le_sum; intro S _
      by_cases sub : S⊆J
      · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact pow_le_pow_of_le_one r.property.1 r.property.2
          (Nat.sub_le_sub_right (card_le_card sub) 1)
      · obtain ⟨j,hj,out⟩ := not_subset.mp sub
        have z := van (fun h => out (inside h)) S hj; dsimp only [c] at z; simp [z]
    rw [← hT,div_pow]; exact (by simpa [div_pow,div_eq_mul_inv,hT] using
      (mul_le_mul_of_nonneg_left raw (pow_nonneg r.property.1 (J.card-1))).trans spectral)
  refine ⟨fun i => ⟨bound i,fun h => sum_eq_zero fun S hS => by
    have e := van h S (mem_filter.mp hS).2; dsimp only [c] at e; simp [e]⟩,?_⟩
  rintro ⟨x,y,hxy⟩; by_contra! no
  have all {S : Finset (Fin n)} (ne : S.Nonempty) : c S=0 := by
    obtain ⟨i,hi⟩ := ne; apply van _ S hi; intro active
    exact (not_le.mpr (no i (inside active) active)) (bound i active)
  have const (x : BoolCube n) : f x=c ∅ := by
    rw [← sum_boolFourierCoeff_mul_cubeChi f x,sum_eq_single ∅]; · simp [c]
    · intro S _ ne; have z := all (nonempty_iff_ne_empty.mpr ne); dsimp only [c] at z; simp [z]
    · simp
  exact hxy ((const x).trans (const y).symm)

end BooleanCube
