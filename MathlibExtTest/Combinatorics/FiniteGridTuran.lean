/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FiniteGridTuran

/-!
# Two points on one coordinate line

An avoiding grid has at most one occupied cell per vertical fiber, and a horizontal
slice attains this bound. In ambient dimension `d + 1` the exact discrete count is
therefore `n ^ d` for positive `n`, giving the continuous growth rate as well.
-/

namespace MetaMathlibExt.FiniteGridTest

open Set Finset

private def pole (d : ℕ) : Fin (d + 1) → ℝ := Fin.snoc 0 1
private def pair (d : ℕ) : Set (Fin (d + 1) → ℝ) := {0, pole d}

private lemma copies {d : ℕ} {A : Set (Fin (d + 1) → ℕ)} :
    CellsContainPatternD A (pair d) ↔ ∃ a ∈ A, ∃ b ∈ A,
      Fin.init a = Fin.init b ∧ a (Fin.last d) < b (Fin.last d) := by
  have in₀ : (0 : Fin (d + 1) → ℝ) ∈ pair d := by simp [pair]
  have in₁ : pole d ∈ pair d := by simp [pair]
  constructor
  · rintro ⟨f, hf, hmem⟩
    refine ⟨_, hmem 0 in₀, _, hmem (pole d) in₁, ?_, hf _ (mem_image_of_mem _ in₀)
      (mem_image_of_mem _ in₁) (by simp [pole])⟩
    funext i; simp [Fin.init, pole]
  · rintro ⟨a, ha, b, hb, he, hlt⟩
    let f (i : Fin (d + 1)) (x : ℝ) := if x = 0 then a i else b i
    refine ⟨f, ?_, ?_⟩
    · rintro i _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
      simp only [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      all_goals induction i using Fin.lastCases <;> simp_all [pole, f]
      norm_num at h
    · intro p hp; rcases hp with (rfl | hp)
      · simpa [f] using ha
      · have eq : p = pole d := hp; subst p
        have E : (fun i ↦ f i (pole d i)) = b := by
          funext i; induction i using Fin.lastCases with
          | last => simp [pole, f]
          | cast i => simpa [pole, f, Fin.init] using congrFun he i
        exact E.symm ▸ hb

private lemma discrete (d n : ℕ) (hn : 0 < n) : patternExD (d + 1) n (pair d) = n ^ d := by
  classical
  let G := Fintype.piFinset (fun _ : Fin d => Finset.range n)
  have size : G.card = n ^ d := by simp [G, Fintype.card_piFinset]
  have bound {A : Finset (Fin (d + 1) → ℕ)} (hA : ∀ a ∈ A, ∀ i, a i < n)
      (hf : ¬ CellsContainPatternD (A : Set _) (pair d)) : A.card ≤ n ^ d := by
    rw [← size]
    apply Finset.card_le_card_of_injOn (fun a ↦ Fin.init a)
    · exact fun a ha ↦ Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hA a ha i.castSucc)
    · intro a ha b hb he
      have hlast : a (Fin.last d) = b (Fin.last d) := by
        rcases lt_trichotomy (a (Fin.last d)) (b (Fin.last d)) with h | h | h
        · exact (hf (copies.mpr ⟨a, ha, b, hb, he, h⟩)).elim
        · exact h
        · exact (hf (copies.mpr ⟨b, hb, a, ha, he.symm, h⟩)).elim
      funext i; induction i using Fin.lastCases with
      | last => exact hlast
      | cast i => exact congrFun he i
  let plane := G.image (fun a ↦ Fin.snoc (α := fun _ => ℕ) a 0)
  have hcard : plane.card = n ^ d := by
    rw [← size]; apply Finset.card_image_of_injective; intro a b h
    simpa using congrArg (fun c : Fin (d + 1) → ℕ ↦ Fin.init c) h
  apply le_antisymm
  · apply csSup_le'; rintro _ ⟨A, hA, rfl, hf⟩; exact bound hA hf
  · apply le_csSup (a := n ^ d) (s := {k | ∃ A : Finset (Fin (d + 1) → ℕ),
        (∀ a ∈ A, ∀ i, a i < n) ∧ A.card = k ∧ ¬ CellsContainPatternD (A : Set _) (pair d)})
    · exact ⟨n ^ d, fun _ ⟨A, hA, eq, hf⟩ ↦ eq ▸ bound hA hf⟩
    · refine ⟨plane, ?_, hcard, ?_⟩
      · rintro _ ha i; obtain ⟨a, hGa, rfl⟩ := Finset.mem_image.mp ha
        induction i using Fin.lastCases with
        | last => simpa using hn
        | cast i =>
          have hm : a i ∈ Finset.range n :=
            (Fintype.mem_piFinset (t := fun _ : Fin d ↦ Finset.range n)).mp hGa i
          simpa using Finset.mem_range.mp hm
      · rintro h; obtain ⟨a, ha, b, hb, _, hlt⟩ := copies.mp h
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
        simp at hlt

example (d : ℕ) : (fun n : ℕ => opxD (d + 1) n (pair d)) =Θ[Filter.atTop]
    (fun n : ℕ => (n : ℝ) ^ d) := by
  have h := opxD_isTheta_patternExD (P := pair d) (by simp [pair])
  apply h.trans; apply Filter.EventuallyEq.isTheta
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [discrete d n hn, Nat.cast_pow]

end MetaMathlibExt.FiniteGridTest
