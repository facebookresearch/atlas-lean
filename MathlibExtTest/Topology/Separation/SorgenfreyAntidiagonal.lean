/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Separation.SorgenfreyAntidiagonal.Examples
import Mathlib.Topology.Separation.GDelta
import Mathlib.Tactic

/-!
# Relative versus absolute label topology, box tangencies and simultaneous colors
-/

noncomputable section
open Set Metric Function Topology.SorgenfreyAntidiagonal Counterexample.SorgenfreyLine
open scoped SorgenfreyLine Function
namespace AntidiagonalSeparationTest

example : ¬ (box 11 2 3 ∩ box 11 5 7).Nonempty := by
  rw [box_overlap _ _ _ (by norm_num) (by norm_num)]; norm_num [Real.dist_eq]
example : (box 11 2 4 ∩ box 11 5 7).Nonempty := by
  rw [box_overlap _ _ _ (by norm_num) (by norm_num)]; norm_num [Real.dist_eq]
example (c : ℝ) (h : Dense (range ((↑) : ℚ → ℝ))) (y : ℝ) :
    point c y ∈ closure (tube c (range ((↑) : ℚ → ℝ)) (fun _ => 1)) :=
  (closure_trace c y _ zero_lt_one).mpr (h y)
example (c : ℝ) : SeparatedNhds (point c '' (∅ : Set ℝ)) (point c '' univ) := by
  simp only [image_empty]
  exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, disjoint_bot_left⟩
example (c : ℝ) : ¬ SeparatedNhds (point c '' {0}) (point c '' {0}) := by
  rintro ⟨U, V, _, _, hu, hv, h⟩; exact disjoint_left.mp h (hu (mem_image_of_mem _ rfl))
    (hv (mem_image_of_mem _ rfl))

-- The original counterexample is already in Mathlib on exactly this Sorgenfrey space.
example : ¬ NormalSpace (ℝₗ × ℝₗ) := not_normalSpace_prod
example (A : Set ℝ) (c : ℝ) : IsClosed (point c '' A) := by
  apply isClosed_of_subset_antidiagonal (c := toReal.symm c)
  rintro _ ⟨x, hx, rfl⟩; change x + (c - x) = c; ring
example : ¬ SeparatedNhds {p : ℝₗ × ℝₗ | p.1 + p.2 = 0 ∧ ∃ r : ℚ, ↑r = p.1}
    {p : ℝₗ × ℝₗ | p.1 + p.2 = 0 ∧ Irrational (toReal p.1)} :=
  not_separatedNhds_rat_irrational_antidiag

example (c : ℝ) : SeparatedNhds (point c '' {x : ℝ | Irrational x}) (point c '' {0}) :=
  (irrational_contrast c).1
example (c : ℝ) : ¬ SeparatedNhds (point c '' {x : ℝ | Irrational x})
    (point c '' range ((↑) : ℚ → ℝ)) := (irrational_contrast c).2
example (c : ℝ) : SeparatedNhds (point c '' range ((↑) : ℚ → ℝ))
    (point c '' range (fun q : ℚ => (q : ℝ) + Real.sqrt 2)) :=
  (dense_pair c _ irrational_sqrt_two).1
example (r : ℝ) (hr : 0 < r) : ¬ Disjoint
    (tube 7 (range ((↑) : ℚ → ℝ)) (fun _ => r))
    (tube 7 (range (fun q : ℚ => (q : ℝ) + Real.sqrt 2)) (fun _ => r)) :=
  (dense_pair 7 _ irrational_sqrt_two).2.1 r hr

example (A : ℕ → Set ℝ) (nonempty : ∀ i, (A i).Nonempty) (small : ∀ i, (A i).Countable)
    (dis : Pairwise (Disjoint on A)) : ∃ U : ℕ → Set (ℝₗ × ℝₗ),
    (∀ i, IsOpen (U i) ∧ point 2 '' A i ⊆ U i) ∧ Pairwise (Disjoint on U) := by
  apply (colors_iff 2 A nonempty dis).mpr; refine ⟨inferInstance, fun i => ?_⟩
  exact Set.Countable.isGδ_compl ((small i).preimage Subtype.val_injective)
example (c : ℝ) : ¬ ∃ U : ℝ → Set (ℝₗ × ℝₗ),
    (∀ i, IsOpen (U i) ∧ point c '' {i} ⊆ U i) ∧ Pairwise (Disjoint on U) := by
  intro h
  have dis : Pairwise (Disjoint on fun i : ℝ => ({i} : Set ℝ)) := fun i j h => by simpa using h
  exact not_countable (α := ℝ) ((colors_iff c _ (fun i => singleton_nonempty i) dis).mp h).1
example (A : Set ℝ) : SeparatedNhds (point 0 '' A) (point 0 '' Aᶜ) ↔
    IsGδ A ∧ IsGδ Aᶜ := full_partition 0 A
example {S A : Set ℝ} (h : A ⊆ S) (c : ℝ) (d : ℝ) :
    SeparatedNhds (point c '' A) (point c '' (S \ A)) ↔
      SeparatedNhds (point d '' A) (point d '' (S \ A)) :=
  (dichotomy c h).trans (dichotomy d h).symm

end AntidiagonalSeparationTest
