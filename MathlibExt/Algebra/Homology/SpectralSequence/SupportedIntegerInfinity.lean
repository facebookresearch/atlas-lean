/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartComposition
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeZeroDifferentialInfinity
import Mathlib.Tactic

/-!
# Stable infinity on a bounded cohomological diagonal

For an integer-indexed cohomological spectral sequence whose second page
vanishes in negative first degree and below a fixed second-degree bound,
the diagonal of total degree n is stationary from r=n-a+2. Incoming
sources then have negative first degree and outgoing targets lie below
the second-degree bound. The existing genuine infinity restart and
zero-differential constructions identify the original infinity term
with that finite page.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **Integer cohomological page shape.** The differential of page $r$ sends
$(p,q)$ to $(p+r,q+1-r)$.

Source: derived here. -/
abbrev integerCohomologicalShape (r : ℤ) : ComplexShape (ℤ × ℤ) :=
  ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)

variable (E : SpectralSequence C integerCohomologicalShape 2)

/-- **Initial zero support at any later page.** A zero term of the original
second page remains zero at every actual later page, through the existing
finite-stage projection and the arithmetic page comparison.

Source: derived here. -/
theorem integerPage_isZero_of_initial (pq : ℤ × ℤ) (r : ℤ) (hr : 2 ≤ r)
    (h0 : IsZero ((E.page 2 (by decide)).X pq)) :
    IsZero ((E.page r hr).X pq) := by
  let k : ℕ := (r - 2).toNat
  have hk : r = 2 + (k : ℤ) := by dsimp only [k]; omega
  have h := nativePage_isZero_of_initial_isZero E pq h0 k
  exact h.of_iso (E.pageXIsoOfEq pq r (2 + (k : ℤ)) hk hr)

variable (a : ℤ)
  (hNeg : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((E.page 2 (by decide)).X pq))
  (hLow : ∀ pq : ℤ × ℤ, pq.2 < a → IsZero ((E.page 2 (by decide)).X pq))

/-- **Vanishing incoming maps after the diagonal bound.** On $p+q=n$ with
$p\ge0$ and $q\ge a$, every incoming differential is zero from $r=n-a+2$.

Source: derived here. -/
theorem supportedIntegerPole_incoming_zero (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q)
    (k : ℕ) (i : ℤ × ℤ) :
    (E.page (2 + ((p + q - a).toNat : ℤ) + (k : ℤ)) (by omega)).d i (p, q) = 0 := by
  let r : ℤ := 2 + ((p + q - a).toNat : ℤ) + (k : ℤ)
  by_cases hi : (integerCohomologicalShape r).Rel i (p, q)
  · have hxy : i + (⟨r, 1 - r⟩ : ℤ × ℤ) = (p, q) := hi
    have hs : i.1 + r = p := congrArg Prod.fst hxy
    have hneg : i.1 < 0 := by dsimp only [r] at hs; omega
    exact (E.integerPage_isZero_of_initial i r (by omega) (hNeg i hneg)).eq_zero_of_src _
  · exact (E.page r (by omega)).shape i (p, q) hi

/-- **Vanishing outgoing maps after the diagonal bound.** Under the same support,
each actual outgoing target lies below $a$ once $r\ge n-a+2$.

Source: derived here. -/
theorem supportedIntegerPole_outgoing_zero (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q)
    (k : ℕ) (j : ℤ × ℤ) :
    (E.page (2 + ((p + q - a).toNat : ℤ) + (k : ℤ)) (by omega)).d (p, q) j = 0 := by
  let r : ℤ := 2 + ((p + q - a).toNat : ℤ) + (k : ℤ)
  by_cases hj : (integerCohomologicalShape r).Rel (p, q) j
  · have hxy : (p, q) + (⟨r, 1 - r⟩ : ℤ × ℤ) = j := hj
    have ht : q + (1 - r) = j.2 := congrArg Prod.snd hxy
    have hlow : j.2 < a := by dsimp only [r] at ht; omega
    exact (E.integerPage_isZero_of_initial j r (by omega) (hLow j hlow)).eq_zero_of_tgt _
  · exact (E.page r (by omega)).shape (p, q) j hj

section Infinity

variable [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]

/-- **Genuine infinity at a supported integer pole.** The original intersection
of cycles, supremum of boundaries and cokernel identify with page $n-a+2$ at
$(p,q)$, where $n=p+q$. Support is used only to prove the actual tail differentials zero.

Source: derived here. -/
def supportedIntegerInfinityIso (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    nativeInfinityPage E (p, q) ≅
      (E.page (2 + ((p + q - a).toNat : ℤ)) (by omega)).X (p, q) := by
  let N : ℕ := (p + q - a).toNat
  let R := E.restrictStart (r₁ := 2 + (N : ℤ)) (by omega)
  have hIn : ∀ (k : ℕ) (i : ℤ × ℤ),
      (R.page (2 + (N : ℤ) + (k : ℤ)) (by omega)).d i (p, q) = 0 := by
    intro k i
    exact E.supportedIntegerPole_incoming_zero a hNeg p q hp hq k i
  have hOut : ∀ (k : ℕ) (j : ℤ × ℤ),
      (R.page (2 + (N : ℤ) + (k : ℤ)) (by omega)).d (p, q) j = 0 := by
    intro k j
    exact E.supportedIntegerPole_outgoing_zero a hLow p q hp hq k j
  exact nativeInfinityRestrictStartIso E (p, q) N ≪≫
    (nativeInfinityIsoOfZeroDifferentials R (p, q) hIn hOut ≪≫
      nativeRestartPageXIso E (p, q) N 0)

/-- **Unsupported infinity terms vanish.** If the original second-page term is
zero, its infinity-cycle subobject and the resulting genuine quotient are zero.

Source: derived here. -/
theorem integerInfinity_isZero_of_initial (pq : ℤ × ℤ)
    (h0 : IsZero ((E.page 2 (by decide)).X pq)) :
    IsZero (nativeInfinityPage E pq) := by
  have hZ : IsZero (nativeInfinityCycles E pq : C) :=
    IsZero.of_mono (nativeInfinityCycles E pq).arrow h0
  exact IsZero.of_epi (nativeInfinityPageProjection E pq) hZ

/-- **Negative first-degree infinity vanishing.** The initial first-degree support
passes to the genuine infinity quotient.

Source: derived here. -/
theorem supportedIntegerInfinity_negative (pq : ℤ × ℤ) (hp : pq.1 < 0) :
    IsZero (nativeInfinityPage E pq) :=
  E.integerInfinity_isZero_of_initial pq (hNeg pq hp)

/-- **Lower second-degree infinity vanishing.** The original lower bound passes
to the actual infinity object.

Source: derived here. -/
theorem supportedIntegerInfinity_below (pq : ℤ × ℤ) (hq : pq.2 < a) :
    IsZero (nativeInfinityPage E pq) :=
  E.integerInfinity_isZero_of_initial pq (hLow pq hq)

end Infinity

end CategoryTheory.SpectralSequence
