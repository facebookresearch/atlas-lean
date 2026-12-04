/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumericalSemigroup.Basic

/-!
# Pseudo-Frobenius numbers and almost symmetry

A proper numerical semigroup is almost symmetric exactly when reflection about its Frobenius
number preserves every pseudo-Frobenius number below the Frobenius number.

Adapted from the Formal-Math repository's formalization of Hirokatsu Nari,
*Symmetries on almost symmetric numerical semigroups* (2011), arXiv:1111.6211,
Proposition-Definition 2.3(2) and the reflection form of Theorem 2.4 (1) iff (3).
-/

@[expose] public section

namespace AddSubmonoid

/-- A natural-number pseudo-Frobenius number is a gap that enters the submonoid on addition
of any nonzero element of the submonoid. -/
def IsPseudoFrobenius (S : AddSubmonoid ℕ) (f : ℕ) : Prop :=
  f ∉ S ∧ ∀ a : ℕ, a ∈ S → a ≠ 0 → f + a ∈ S

/-- Almost symmetry relative to a supplied Frobenius number `F`: each natural-number gap
reflects to an element of the semigroup or is itself pseudo-Frobenius. Use with a witness
of `FrobeniusNumber F (S : Set ℕ)`. -/
def AlmostSymmetric (S : AddSubmonoid ℕ) (F : ℕ) : Prop :=
  ∀ z : ℕ, z ∉ S → F - z ∈ S ∨ S.IsPseudoFrobenius z

end AddSubmonoid

/-- The Frobenius number of a submonoid is pseudo-Frobenius. -/
theorem FrobeniusNumber.isPseudoFrobenius {S : AddSubmonoid ℕ} {F : ℕ}
    (hF : FrobeniusNumber F (S : Set ℕ)) : S.IsPseudoFrobenius F := by
  rw [frobeniusNumber_iff, AddSubmonoid.closure_eq] at hF
  exact ⟨hF.1, fun a _ ha => hF.2 _ (by omega)⟩

namespace AddSubmonoid

/-- Nari's reflection criterion for almost symmetry of a numerical semigroup with
Frobenius number `F`. The condition excludes `F` itself, whose reflection is zero. -/
theorem almostSymmetric_iff_reflection {S : AddSubmonoid ℕ} {F : ℕ}
    (hF : FrobeniusNumber F (S : Set ℕ)) :
    S.AlmostSymmetric F ↔ ∀ f : ℕ, S.IsPseudoFrobenius f → f ≠ F →
      S.IsPseudoFrobenius (F - f) := by
  have hfinite : S.IsNumericalSemigroup := by
    simpa only [AddSubmonoid.closure_eq] using hF.isNumericalSemigroup_closure
  have hmax : IsGreatest {k : ℕ | k ∉ S} F := by
    simpa only [FrobeniusNumber, AddSubmonoid.closure_eq] using hF
  constructor
  · intro hAS f hf hne
    have hle : f ≤ F := hmax.2 hf.1
    have hgap : F - f ∉ S := by
      intro hm
      have hsum := hf.2 (F - f) hm (by omega)
      exact hmax.1 (Nat.add_sub_of_le hle ▸ hsum)
    exact (hAS _ hgap).resolve_left fun hm => hf.1 (Nat.sub_sub_self hle ▸ hm)
  · intro href z hz
    by_cases hpz : S.IsPseudoFrobenius z
    · exact Or.inr hpz
    · left
      -- Pick a largest gap obtainable from z by adding a semigroup element.
      let reachable : Set ℕ := {p | p ∉ S ∧ ∃ k ∈ S, p = z + k}
      have hfin : reachable.Finite := Set.Finite.subset hfinite fun _ hp => hp.1
      obtain ⟨p, hp, hpmax⟩ :=
        hfin.exists_maximal ⟨z, hz, 0, S.zero_mem, (Nat.add_zero z).symm⟩
      obtain ⟨hgap, k, hk, hpk⟩ := hp
      have hpf : S.IsPseudoFrobenius p := by
        refine ⟨hgap, fun a ha ha0 => ?_⟩
        by_contra hpa
        have hreachable : p + a ∈ reachable :=
          ⟨hpa, k + a, S.add_mem hk ha, by rw [hpk, Nat.add_assoc]⟩
        have := hpmax hreachable (Nat.le_add_right p a)
        omega
      by_cases hpF : p = F
      · have heq : F - z = k := by omega
        exact heq ▸ hk
      · have hk0 : k ≠ 0 := by
          rintro rfl
          rw [Nat.add_zero] at hpk
          exact hpz (hpk ▸ hpf)
        have hp_le : p ≤ F := hmax.2 hgap
        have heq : F - p + k = F - z := by omega
        exact heq ▸ (href p hpf hpF).2 k hk hk0

end AddSubmonoid
