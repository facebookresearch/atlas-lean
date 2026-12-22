/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeBoundaryStabilization
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeZeroDifferentialInfinity

/-! # Nonnegative-first-degree boundaries and genuine native three/four infinity poles -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  (E : E₂CohomologicalSpectralSequence C)
  (hNeg : ∀ p q : ℤ, p < 0 → IsZero ((E.page 2 (by omega)).X (p, q)))

include hNeg

/-- Initial negative first-degree vanishing persists on every actual native page. -/
theorem nativeNegativeFirstDegree_isZero (k : ℕ) (p q : ℤ) (hp : p < 0) :
    IsZero ((E.page (2 + (k : ℤ)) (by omega)).X (p, q)) :=
  nativePage_isZero_of_initial_isZero E (p, q) (hNeg p q hp) k

/-- Above the first-degree bound, every actual incoming differential has zero source. -/
theorem nativeIncoming_zero_above_firstDegree (p : ℕ) (q : ℤ) (k : ℕ) (hk : p ≤ k) :
    ∀ i, (E.page (2 + (k : ℤ)) (by omega)).d i ((p : ℤ), q) = 0 := by
  intro i
  by_cases hi : (ComplexShape.up' (⟨2 + (k : ℤ), 1 - (2 + (k : ℤ))⟩ : ℤ × ℤ)).Rel
      i ((p : ℤ), q)
  · change i + (⟨2 + (k : ℤ), 1 - (2 + (k : ℤ))⟩ : ℤ × ℤ) = ((p : ℤ), q) at hi
    have h₁ := congrArg Prod.fst hi
    have hp : i.1 < 0 := by change i.1 + (2 + (k : ℤ)) = (p : ℤ) at h₁; omega
    exact (nativeNegativeFirstDegree_isZero E hNeg k i.1 i.2 hp).eq_of_src _ 0
  · exact HomologicalComplex.shape _ _ _ hi

section Infinity

variable [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]

/-- The genuine native boundary union at nonnegative first degree is an actual
finite boundary stage, with the original arbitrary integer second degree. -/
theorem nativeInfinityBoundaries_nonnegative_firstDegree (p : ℕ) (q : ℤ) :
    nativeInfinityBoundaries E ((p : ℤ), q) = nativeBoundaries E ((p : ℤ), q) p :=
  nativeInfinityBoundaries_eq_of_incoming_zero E ((p : ℤ), q) p
    (fun k hk => nativeIncoming_zero_above_firstDegree E hNeg p q k hk)

/-- The genuine native infinity pole is the original three-annihilated initial
term when the actual outgoing positions are four-annihilated and negative columns vanish. -/
def nativeNonnegativeThreeFourPoleIso (q : ℤ)
    (h₃ : (3 : ℤ) • 𝟙 ((E.page 2 (by omega)).X (0, q)) = 0)
    (h₄ : ∀ r : ℕ, 2 ≤ r →
      (4 : ℤ) • 𝟙 ((E.page 2 (by omega)).X ((r : ℤ), q + 1 - (r : ℤ))) = 0) :
    nativeInfinityPage E (0, q) ≅ (E.page 2 (by omega)).X (0, q) :=
  nativeInfinityThreeFourPoleIso E (0, q) h₃ (fun k j hj => by
    change (0, q) + (⟨2 + (k : ℤ), 1 - (2 + (k : ℤ))⟩ : ℤ × ℤ) = j at hj
    have h₀ := congrArg Prod.fst hj
    have h₁ := congrArg Prod.snd hj
    obtain rfl : j = (((2 + k : ℕ) : ℤ), q + 1 - ((2 + k : ℕ) : ℤ)) := by
      apply Prod.ext <;> dsimp at h₀ h₁ ⊢ <;> omega
    exact h₄ (2 + k) (by omega))
    (fun k i hi => by
      change i + (⟨2 + (k : ℤ), 1 - (2 + (k : ℤ))⟩ : ℤ × ℤ) = (0, q) at hi
      have h₁ := congrArg Prod.fst hi
      exact hNeg i.1 i.2 (by change i.1 + (2 + (k : ℤ)) = 0 at h₁; omega))

/-- A nonzero original three/four pole stays nonzero at the genuine native infinity page. -/
theorem nativeNonnegativeThreeFourPole_not_isZero (q : ℤ)
    (h₃ : (3 : ℤ) • 𝟙 ((E.page 2 (by omega)).X (0, q)) = 0)
    (h₄ : ∀ r : ℕ, 2 ≤ r →
      (4 : ℤ) • 𝟙 ((E.page 2 (by omega)).X ((r : ℤ), q + 1 - (r : ℤ))) = 0)
    (h : ¬ IsZero ((E.page 2 (by omega)).X (0, q))) :
    ¬ IsZero (nativeInfinityPage E (0, q)) := by
  intro h∞
  exact h (IsZero.of_iso h∞ (nativeNonnegativeThreeFourPoleIso E hNeg q h₃ h₄).symm)

end Infinity

end CategoryTheory.SpectralSequence
