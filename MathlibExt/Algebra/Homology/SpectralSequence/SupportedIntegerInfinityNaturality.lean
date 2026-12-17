/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.FiveTermInfinityNaturality

/-!
# Naturality of the supported integer infinity comparison

Initial support earns zero incoming and outgoing tails beyond the
total-degree bound. The existing infinity comparison then commutes
with every morphism of the same integer spectral sequences.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
  {E F : SpectralSequence C integerCohomologicalShape 2}

/-- **Supported integer infinity coefficient square.** If the initial
pages have no negative first degree and no second degree below \(a\),
the genuine infinity comparison at \((p,q)\) commutes with the original
map on the finite page \(2+(p+q-a)\).

Source: derived here. -/
@[reassoc]
theorem supportedIntegerInfinityIso_naturality (φ : E ⟶ F) (a : ℤ)
    (hNegE : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hLowE : ∀ pq : ℤ × ℤ, pq.2 < a → IsZero ((E.page 2 (by decide)).X pq))
    (hNegF : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((F.page 2 (by decide)).X pq))
    (hLowF : ∀ pq : ℤ × ℤ, pq.2 < a → IsZero ((F.page 2 (by decide)).X pq))
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    nativeInfinityMap φ (p, q) ≫ (F.supportedIntegerInfinityIso a hNegF hLowF p q hp hq).hom =
      (E.supportedIntegerInfinityIso a hNegE hLowE p q hp hq).hom ≫
        (φ.hom (2 + ((p + q - a).toNat : ℤ)) (by omega)).f (p, q) := by
  let N : ℕ := (p + q - a).toNat
  have hInE : ∀ (k : ℕ) (i : ℤ × ℤ), ((E.restrictStart
      (r₁ := 2 + (N : ℤ)) (by omega)).page (2 + (N : ℤ) + (k : ℤ)) (by omega)).d i (p, q) = 0 := by
    intro k i
    exact E.supportedIntegerPole_incoming_zero a hNegE p q hp hq k i
  have hOutE : ∀ (k : ℕ) (j : ℤ × ℤ), ((E.restrictStart
      (r₁ := 2 + (N : ℤ)) (by omega)).page (2 + (N : ℤ) + (k : ℤ)) (by omega)).d (p, q) j = 0 := by
    intro k j
    exact E.supportedIntegerPole_outgoing_zero a hLowE p q hp hq k j
  have hInF : ∀ (k : ℕ) (i : ℤ × ℤ), ((F.restrictStart
      (r₁ := 2 + (N : ℤ)) (by omega)).page (2 + (N : ℤ) + (k : ℤ)) (by omega)).d i (p, q) = 0 := by
    intro k i
    exact F.supportedIntegerPole_incoming_zero a hNegF p q hp hq k i
  have hOutF : ∀ (k : ℕ) (j : ℤ × ℤ), ((F.restrictStart
      (r₁ := 2 + (N : ℤ)) (by omega)).page (2 + (N : ℤ) + (k : ℤ)) (by omega)).d (p, q) j = 0 := by
    intro k j
    exact F.supportedIntegerPole_outgoing_zero a hLowF p q hp hq k j
  simpa only [supportedIntegerInfinityIso] using
    nativeRestartZeroTailInfinityComparison_naturality φ (p, q) N hInE hOutE hInF hOutF

end CategoryTheory.SpectralSequence
