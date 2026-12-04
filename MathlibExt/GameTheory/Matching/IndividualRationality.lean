/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TwoSidedMatching

/-! # Individual rationality of partial assignments
An outside option must be acceptable on both sides: each matched partner is ranked above being
unmatched. Pairwise blocking and individual rationality together are library stability. -/

@[expose] public section
namespace MathlibExt.GameTheory.Matching.PartialAssignment
open MathlibExt.GameTheory.Matching.RuralHospitals

section Predicates

variable {M W : Type*}

/-- Individual rationality: nobody prefers the outside option to the assigned partner. These are
the first two conjuncts of `IsStableSingle`. -/
def IsIR (mp : MPrefsSingle M W) (wp : WPrefsSingle M W) (μ : M ≃. W) : Prop :=
  (∀ m, ¬ (mp m).lt none (μ m)) ∧ ∀ w, ¬ (wp w).lt none (μ.symm w)

/-- The pair `(m, w)` blocks `μ`: each prefers the other to the assigned partner (the third
conjunct of `IsStableSingle`; the partner may be the outside option). -/
def Blocks (mp : MPrefsSingle M W) (wp : WPrefsSingle M W) (μ : M ≃. W) (m : M) (w : W) :
    Prop :=
  (mp m).lt (some w) (μ m) ∧ (wp w).lt (some m) (μ.symm w)

variable {mp : MPrefsSingle M W} {wp : WPrefsSingle M W} {μ : M ≃. W}

theorem isStableSingle_iff : IsStableSingle mp wp μ ↔ IsIR mp wp μ ∧ ∀ m w, ¬ Blocks mp wp μ m w :=
  ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

/-- An assignment is IR exactly when every matched pair is mutually
acceptable. -/
theorem isIR_iff_acceptable :
    IsIR mp wp μ ↔ ∀ m w, μ m = some w → Acceptable (mp m) w ∧ Acceptable (wp w) m := by
  constructor
  · rintro ⟨hm, hw⟩ m w h
    have hs : μ.symm w = some m := μ.eq_some_iff.2 h
    refine ⟨((mp m).total (Option.some_ne_none w)).resolve_right fun h' => hm m ?_,
      ((wp w).total (Option.some_ne_none m)).resolve_right fun h' => hw w ?_⟩
    · rwa [h]
    · rwa [hs]
  · intro hacc
    refine ⟨fun m hlt => ?_, fun w hlt => ?_⟩
    · cases hmm : μ m with
      | none => rw [hmm] at hlt; exact (mp m).irrefl _ hlt
      | some w => rw [hmm] at hlt; exact (mp m).irrefl _ ((mp m).trans hlt (hacc m w hmm).1)
    · cases hs : μ.symm w with
      | none => rw [hs] at hlt; exact (wp w).irrefl _ hlt
      | some m =>
        rw [hs] at hlt
        exact (wp w).irrefl _ ((wp w).trans hlt (hacc m w (μ.eq_some_iff.1 hs)).2)

/-- If everyone ranks the outside option last, every assignment
is IR. -/
theorem isIR_of_isCompleteList (hm : ∀ m, IsCompleteList (mp m)) (hw : ∀ w, IsCompleteList (wp w))
    (μ : M ≃. W) : IsIR mp wp μ :=
  isIR_iff_acceptable.2 fun m w _ => ⟨hm m w, hw w m⟩

end Predicates

end MathlibExt.GameTheory.Matching.PartialAssignment
