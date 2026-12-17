/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.SupportedIntegerInfinity
public import MathlibExt.Algebra.Homology.ShortComplex.ZeroDifferentialHomologyEndpoints
import Mathlib.Tactic

/-!
# The native transgression and its third-page endpoints

For an original first-quadrant cohomological spectral sequence, d2 from
(0,1) to (2,0) has no incoming term at its source and no outgoing term at
its target. Native homology identifies the actual third-page terms with
its kernel and cokernel. No abutment or composition Iso is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  (E : SpectralSequence C integerCohomologicalShape 2)
  (hNeg : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((E.page 2 (by decide)).X pq))
  (hLow : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((E.page 2 (by decide)).X pq))

/-- **Original d2 transgression.** The cohomological page shape gives the
actual differential E2(0,1)→E2(2,0).

Source: derived here. -/
abbrev nativeFiveTermTransgression :
    (E.page 2 (by decide)).X (0, 1) ⟶ (E.page 2 (by decide)).X (2, 0) :=
  (E.page 2 (by decide)).d (0, 1) (2, 0)

/-- **Third-page kernel of the original transgression.** First-quadrant
support kills the incoming source at (-2,2), so the native successor page
at (0,1) is the kernel of the original d2 map.

Source: derived here. -/
def nativeFiveTermPageThreeKernelIso :
    (E.page 3 (by decide)).X (0, 1) ≅ kernel E.nativeFiveTermTransgression := by
  let P := E.page 2 (by decide)
  have hi : (integerCohomologicalShape 2).Rel (-2, 2) (0, 1) := by
    change ((-2, 2) : ℤ × ℤ) + (2, -1) = (0, 1)
    norm_num
  have hj : (integerCohomologicalShape 2).Rel (0, 1) (2, 0) := by
    change ((0, 1) : ℤ × ℤ) + (2, -1) = (2, 0)
    norm_num
  have hf : (P.sc' (-2, 2) (0, 1) (2, 0)).f = 0 :=
    (hNeg (-2, 2) (by norm_num)).eq_zero_of_src _
  exact (E.iso 2 3 (0, 1) (by decide) (by decide)).symm ≪≫
    P.homologyIsoSc' (-2, 2) (0, 1) (2, 0)
      ((integerCohomologicalShape 2).prev_eq' hi)
      ((integerCohomologicalShape 2).next_eq' hj) ≪≫
    (P.sc' (-2, 2) (0, 1) (2, 0)).homologyKernelIsoOfLeftZero hf

/-- **Third-page cokernel of the original transgression.** First-quadrant
support kills the outgoing target (4,-1), so the native successor page
at (2,0) is the cokernel of the original d2 map.

Source: derived here. -/
def nativeFiveTermPageThreeCokernelIso :
    (E.page 3 (by decide)).X (2, 0) ≅ cokernel E.nativeFiveTermTransgression := by
  let P := E.page 2 (by decide)
  have hi : (integerCohomologicalShape 2).Rel (0, 1) (2, 0) := by
    change ((0, 1) : ℤ × ℤ) + (2, -1) = (2, 0)
    norm_num
  have hj : (integerCohomologicalShape 2).Rel (2, 0) (4, -1) := by
    change ((2, 0) : ℤ × ℤ) + (2, -1) = (4, -1)
    norm_num
  have hg : (P.sc' (0, 1) (2, 0) (4, -1)).g = 0 :=
    (hLow (4, -1) (by norm_num)).eq_zero_of_tgt _
  exact (E.iso 2 3 (2, 0) (by decide) (by decide)).symm ≪≫
    P.homologyIsoSc' (0, 1) (2, 0) (4, -1)
      ((integerCohomologicalShape 2).prev_eq' hi)
      ((integerCohomologicalShape 2).next_eq' hj) ≪≫
    (P.sc' (0, 1) (2, 0) (4, -1)).homologyCokernelIsoOfRightZero hg

/-- **Incoming-zero tail in the low-degree rectangle.** If p<3, every
incoming source at page 3+k has negative first degree and is zero.

Source: derived here. -/
theorem nativeFiveTermIncomingTail_zero (pq : ℤ × ℤ) (hp : pq.1 < 3)
    (k : ℕ) (i : ℤ × ℤ) :
    (E.page (3 + (k : ℤ)) (by omega)).d i pq = 0 := by
  by_cases hi : (integerCohomologicalShape (3 + (k : ℤ))).Rel i pq
  · have hx : i + (⟨3 + (k : ℤ), 1 - (3 + (k : ℤ))⟩ : ℤ × ℤ) = pq := hi
    have h := congrArg Prod.fst hx
    have hneg : i.1 < 0 := by omega
    exact (E.integerPage_isZero_of_initial i (3 + (k : ℤ)) (by omega)
      (hNeg i hneg)).eq_zero_of_src _
  · exact (E.page (3 + (k : ℤ)) (by omega)).shape i pq hi

/-- **Outgoing-zero tail in the low-degree rectangle.** If q<2, every
outgoing target at page 3+k has negative second degree and is zero.

Source: derived here. -/
theorem nativeFiveTermOutgoingTail_zero (pq : ℤ × ℤ) (hq : pq.2 < 2)
    (k : ℕ) (j : ℤ × ℤ) :
    (E.page (3 + (k : ℤ)) (by omega)).d pq j = 0 := by
  by_cases hj : (integerCohomologicalShape (3 + (k : ℤ))).Rel pq j
  · have hx : pq + (⟨3 + (k : ℤ), 1 - (3 + (k : ℤ))⟩ : ℤ × ℤ) = j := hj
    have h := congrArg Prod.snd hx
    have hlow : j.2 < 0 := by omega
    exact (E.integerPage_isZero_of_initial j (3 + (k : ℤ)) (by omega)
      (hLow j hlow)).eq_zero_of_tgt _
  · exact (E.page (3 + (k : ℤ)) (by omega)).shape pq j hj

section Infinity

variable [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]

/-- **Original infinity in the low-degree rectangle.** For p<3 and q<2,
the original genuine infinity term is the actual third-page term; both
original tails vanish by first-quadrant support.

Source: derived here. -/
def nativeFiveTermInfinityPageThreeIso
    (pq : ℤ × ℤ) (hp : pq.1 < 3) (hq : pq.2 < 2) :
    nativeInfinityPage E pq ≅ (E.page 3 (by decide)).X pq := by
  let R := E.restrictStart (r₁ := 3) (by decide)
  have hIn : ∀ k i, (R.page (3 + (k : ℤ)) (by omega)).d i pq = 0 := by
    intro k i
    exact E.nativeFiveTermIncomingTail_zero hNeg pq hp k i
  have hOut : ∀ k j, (R.page (3 + (k : ℤ)) (by omega)).d pq j = 0 := by
    intro k j
    exact E.nativeFiveTermOutgoingTail_zero hLow pq hq k j
  exact nativeInfinityRestrictStartIso E pq 1 ≪≫
    nativeInfinityIsoOfZeroDifferentials R pq hIn hOut ≪≫
      nativeRestartPageXIso E pq 1 0

/-- **First nonzero bottom-row pole.** At (1,0), every original incoming
source and outgoing target is outside the first quadrant from page two.
The actual genuine infinity term is the original E2(1,0) object.

Source: derived here. -/
def nativeFiveTermFirstPoleInfinityIso :
    nativeInfinityPage E (1, 0) ≅ (E.page 2 (by decide)).X (1, 0) := by
  have hIn : ∀ k i, (E.page (2 + (k : ℤ)) (by omega)).d i (1, 0) = 0 := by
    intro k i
    by_cases hi : (integerCohomologicalShape (2 + (k : ℤ))).Rel i (1, 0)
    · have hx : i + (⟨2 + (k : ℤ), 1 - (2 + (k : ℤ))⟩ : ℤ × ℤ) = (1, 0) := hi
      have hs := congrArg Prod.fst hx
      have hp : i.1 < 0 := by omega
      exact (E.integerPage_isZero_of_initial i (2 + (k : ℤ)) (by omega)
        (hNeg i hp)).eq_zero_of_src _
    · exact (E.page (2 + (k : ℤ)) (by omega)).shape i (1, 0) hi
  have hOut : ∀ k j, (E.page (2 + (k : ℤ)) (by omega)).d (1, 0) j = 0 := by
    intro k j
    by_cases hj : (integerCohomologicalShape (2 + (k : ℤ))).Rel (1, 0) j
    · have hx : (1, 0) + (⟨2 + (k : ℤ), 1 - (2 + (k : ℤ))⟩ : ℤ × ℤ) = j := hj
      have ht := congrArg Prod.snd hx
      have hq : j.2 < 0 := by omega
      exact (E.integerPage_isZero_of_initial j (2 + (k : ℤ)) (by omega)
        (hLow j hq)).eq_zero_of_tgt _
    · exact (E.page (2 + (k : ℤ)) (by omega)).shape (1, 0) j hj
  exact nativeInfinityIsoOfZeroDifferentials E (1, 0) hIn hOut

/-- **Genuine infinity kernel of d2.** The original infinity term at (0,1)
is the kernel of the original transgression E2(0,1)→E2(2,0).

Source: derived here. -/
def nativeFiveTermInfinityKernelIso :
    nativeInfinityPage E (0, 1) ≅ kernel E.nativeFiveTermTransgression :=
  E.nativeFiveTermInfinityPageThreeIso hNeg hLow (0, 1) (by decide) (by decide) ≪≫
    E.nativeFiveTermPageThreeKernelIso hNeg

/-- **Genuine infinity cokernel of d2.** The original infinity term at (2,0)
is the cokernel of the original transgression E2(0,1)→E2(2,0).

Source: derived here. -/
def nativeFiveTermInfinityCokernelIso :
    nativeInfinityPage E (2, 0) ≅ cokernel E.nativeFiveTermTransgression :=
  E.nativeFiveTermInfinityPageThreeIso hNeg hLow (2, 0) (by decide) (by decide) ≪≫
    E.nativeFiveTermPageThreeCokernelIso hLow

end Infinity

end CategoryTheory.SpectralSequence
