/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Metrizable.RelativeDiagonal
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic

/-! # Countable separation for the one-point extension of two discrete sheets -/

public noncomputable section

open Topology TopologicalSpace Set Filter Function unitInterval
open scoped OnePoint

namespace RelativeDiagonal

variable (D : Type*) [TopologicalSpace D] [DiscreteTopology D]

local notation "π" => OnePoint.map (Prod.fst : D × Bool → D)

private lemma projection_continuous : Continuous π := by
  rw [OnePoint.continuous_map_iff, coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact,
    cocompact_eq_cofinite, cocompact_eq_cofinite]
  refine ⟨continuous_fst, Tendsto.cofinite_of_finite_preimage_singleton fun d ↦ ?_⟩
  apply Finite.of_injective (fun z : ↥((Prod.fst : D × Bool → D) ⁻¹' {d}) ↦ z.val.2)
  intro a b he; apply Subtype.ext; exact Prod.ext (a.prop.trans b.prop.symm) he

/-- **A two-sheet projection with a countability threshold for its relative diagonal.**

Give $D$ the discrete topology. Extend the projection $D\times\{0,1\}\to D$ to a map of the
one-point extensions by sending infinity to infinity. The extension is continuous. Its diagonal
in the space of same-image pairs is a countable intersection of open sets if and only if $D$ is
countable. This includes finite and empty $D$.

Source: Example derived here for relative metrization. O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§16, 16.Yx–Zx, p. 91, supply context for ordinary embedding and metrization only. -/
theorem two_sheet_criterion : Continuous π ∧
    (IsGδ {p : {p : OnePoint (D × Bool) × OnePoint (D × Bool) // π p.1 = π p.2} | p.val.1 = p.val.2}
      ↔ Countable D) := by
  refine ⟨projection_continuous D, ?_⟩
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (embedding_iff (projection_continuous D)).mp h
    have ht := (OnePoint.continuous_iff_from_discrete _).mp g.continuous
    have hc := ht.countable_compl_preimage_ker
    rw [ker_nhds] at hc
    let bad := {z : D × Bool | g (OnePoint.some z) ≠ g ∞}
    have small : bad.Countable := hc
    have hin (b : Bool) : Injective (fun d : D ↦ (d,b)) := fun _ _ he ↦ congrArg Prod.fst he
    have cover : (univ : Set D) ⊆ (fun d ↦ (d,false)) ⁻¹' bad ∪ (fun d ↦ (d,true)) ⁻¹' bad := by
      intro d _; by_contra hn
      have h₀ : g (OnePoint.some (d,false)) = g ∞ := by simpa [bad] using fun h ↦ hn (Or.inl h)
      have h₁ : g (OnePoint.some (d,true)) = g ∞ := by simpa [bad] using fun h ↦ hn (Or.inr h)
      have he := hg.injective (a₁ := OnePoint.some (d,false)) (a₂ := OnePoint.some (d,true))
        (Prod.ext (by rfl) (h₀.trans h₁.symm))
      exact Bool.false_ne_true (congrArg Prod.snd (OnePoint.coe_injective he))
    exact countable_univ_iff.mp
      (((small.preimage (hin false)).union (small.preimage (hin true))).mono cover)
  · intro h
    have : Countable (OnePoint (D × Bool)) := inferInstanceAs (Countable (Option (D × Bool)))
    exact (lindelof_iff (projection_continuous D)).mpr (to_countable _).isLindelof

end RelativeDiagonal
