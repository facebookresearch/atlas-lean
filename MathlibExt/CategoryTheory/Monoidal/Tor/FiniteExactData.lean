/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.FiniteLengthExact
public import MathlibExt.Algebra.Category.ModuleCat.NativeTorLongExactUniverse
public import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerSplit
public meta import Lean.Elab.Tactic.Omega

/-!
# Finite Tor data in short-exact coefficient sequences

For a short-exact sequence of first coefficients and an arbitrary fixed second module,
finite Tor data for any two coefficients construct finite data for the third. The native
Tor exact windows give the finite-length and vanishing results. In degree zero, the right
coefficient is a quotient by tensor right exactness.

The commutative ring and the module carriers lie in a common universe. The chosen cutoffs
need not be minimal: the middle and left constructors use maxima, while the right
constructor includes the one-degree shift of the connecting homomorphism. Neither
coefficient needs to be flat, and the short exact sequence need not split.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.FiniteTorData

variable (R : Type u) [CommRing R]
  (N : ModuleCat.{u} R) {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)

/-- In a short exact sequence `0 → A → B → C → 0`, finite data for `Tor(A,N)` and
`Tor(C,N)` give finite data for `Tor(B,N)` at the maximum of the two cutoffs. -/
def ofExactMiddle (h₁ : FiniteTorData R S.X₁ N) (h₃ : FiniteTorData R S.X₃ N) :
    FiniteTorData R S.X₂ N where
  cutoff := max h₁.cutoff h₃.cutoff
  length_ne_top j _hj := by
    let W := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst.{u, 0} R N S hS j
    let hW := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst_exact.{u, 0} R N S hS j
    let Q := W.sc' hW.toIsComplex 3 4 5 (by decide) (by decide) (by decide)
    have hQ : Q.Exact := hW.exact' 3 4 5 (by decide) (by decide) (by decide)
    have hleft : IsFiniteLength R Q.X₁ :=
      Module.length_ne_top_iff.mp (length_ne_top_all R h₁ j)
    have hright : IsFiniteLength R Q.X₃ :=
      Module.length_ne_top_iff.mp (length_ne_top_all R h₃ j)
    exact Module.length_ne_top_iff.mpr
      (Q.isFiniteLength_middle_of_exact hQ hleft hright)
  vanishes j hj := by
    let W := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst.{u, 0} R N S hS j
    let hW := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst_exact.{u, 0} R N S hS j
    let Q := W.sc' hW.toIsComplex 3 4 5 (by decide) (by decide) (by decide)
    have hQ : Q.Exact := hW.exact' 3 4 5 (by decide) (by decide) (by decide)
    have hleft : IsZero Q.X₁ := h₁.vanishes j ((le_max_left _ _).trans hj)
    have hright : IsZero Q.X₃ := h₃.vanishes j ((le_max_right _ _).trans hj)
    exact hQ.isZero_X₂ (hleft.eq_of_src _ _) (hright.eq_of_tgt _ _)

/-- The middle data retain the maximum of the endpoint cutoffs. -/
@[simp]
theorem ofExactMiddle_cutoff (h₁ : FiniteTorData R S.X₁ N)
    (h₃ : FiniteTorData R S.X₃ N) :
    (ofExactMiddle R N hS h₁ h₃).cutoff = max h₁.cutoff h₃.cutoff :=
  rfl

/-- In a short exact sequence `0 → A → B → C → 0`, finite data for `Tor(B,N)` and
`Tor(C,N)` give finite data for `Tor(A,N)`. The cutoff is the maximum of the given cutoffs,
using the exact row `Tor_{j+1}(C,N) → Tor_j(A,N) → Tor_j(B,N)`. -/
def ofExactLeft (h₂ : FiniteTorData R S.X₂ N) (h₃ : FiniteTorData R S.X₃ N) :
    FiniteTorData R S.X₁ N where
  cutoff := max h₂.cutoff h₃.cutoff
  length_ne_top j _hj := by
    let W := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst.{u, 0} R N S hS j
    let hW := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst_exact.{u, 0} R N S hS j
    let Q := W.sc' hW.toIsComplex 2 3 4 (by decide) (by decide) (by decide)
    have hQ : Q.Exact := hW.exact' 2 3 4 (by decide) (by decide) (by decide)
    have hleft : IsFiniteLength R Q.X₁ :=
      Module.length_ne_top_iff.mp (length_ne_top_all R h₃ (j + 1))
    have hright : IsFiniteLength R Q.X₃ :=
      Module.length_ne_top_iff.mp (length_ne_top_all R h₂ j)
    exact Module.length_ne_top_iff.mpr
      (Q.isFiniteLength_middle_of_exact hQ hleft hright)
  vanishes j hj := by
    let W := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst.{u, 0} R N S hS j
    let hW := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst_exact.{u, 0} R N S hS j
    let Q := W.sc' hW.toIsComplex 2 3 4 (by decide) (by decide) (by decide)
    have hQ : Q.Exact := hW.exact' 2 3 4 (by decide) (by decide) (by decide)
    have hleft : IsZero Q.X₁ :=
      h₃.vanishes (j + 1) ((le_max_right _ _).trans (hj.trans (Nat.le_succ j)))
    have hright : IsZero Q.X₃ := h₂.vanishes j ((le_max_left _ _).trans hj)
    exact hQ.isZero_X₂ (hleft.eq_of_src _ _) (hright.eq_of_tgt _ _)

/-- The left data retain the maximum of the middle and right cutoffs. -/
@[simp]
theorem ofExactLeft_cutoff (h₂ : FiniteTorData R S.X₂ N)
    (h₃ : FiniteTorData R S.X₃ N) :
    (ofExactLeft R N hS h₂ h₃).cutoff = max h₂.cutoff h₃.cutoff :=
  rfl

/-- In a short exact sequence `0 → A → B → C → 0`, finite data for `Tor(A,N)` and
`Tor(B,N)` give finite data for `Tor(C,N)` at `max c_B (c_A + 1)`. The shift accounts for
`Tor_j(C,N) → Tor_{j-1}(A,N)`; degree zero follows from the epic tensor quotient map. -/
def ofExactRight (h₁ : FiniteTorData R S.X₁ N) (h₂ : FiniteTorData R S.X₂ N) :
    FiniteTorData R S.X₃ N where
  cutoff := max h₂.cutoff (h₁.cutoff + 1)
  length_ne_top j _hj := by
    cases j with
    | zero =>
      let g := ((Tor (ModuleCat.{u} R) 0).map S.g).app N
      have hg : Epi g :=
        ModuleCat.UniverseTensor.nativeTor_epi_zero_first.{u, 0} R N S hS
      have hmiddle : IsFiniteLength R (((Tor (ModuleCat.{u} R) 0).obj S.X₂).obj N) :=
        Module.length_ne_top_iff.mp (length_ne_top_all R h₂ 0)
      exact Module.length_ne_top_iff.mpr
        (hmiddle.of_surjective (f := g.hom) ((ModuleCat.epi_iff_surjective g).mp hg))
    | succ q =>
      let W := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst.{u, 0} R N S hS q
      let hW := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst_exact.{u, 0} R N S hS q
      let Q := W.sc' hW.toIsComplex 1 2 3 (by decide) (by decide) (by decide)
      have hQ : Q.Exact := hW.exact' 1 2 3 (by decide) (by decide) (by decide)
      have hleft : IsFiniteLength R Q.X₁ :=
        Module.length_ne_top_iff.mp (length_ne_top_all R h₂ (q + 1))
      have hright : IsFiniteLength R Q.X₃ :=
        Module.length_ne_top_iff.mp (length_ne_top_all R h₁ q)
      exact Module.length_ne_top_iff.mpr
        (Q.isFiniteLength_middle_of_exact hQ hleft hright)
  vanishes j hj := by
    cases j with
    | zero =>
      have h := (le_max_right h₂.cutoff (h₁.cutoff + 1)).trans hj
      omega
    | succ q =>
      let W := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst.{u, 0} R N S hS q
      let hW := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst_exact.{u, 0} R N S hS q
      let Q := W.sc' hW.toIsComplex 1 2 3 (by decide) (by decide) (by decide)
      have hQ : Q.Exact := hW.exact' 1 2 3 (by decide) (by decide) (by decide)
      have hleft : IsZero Q.X₁ := h₂.vanishes (q + 1) ((le_max_left _ _).trans hj)
      have hright : IsZero Q.X₃ := h₁.vanishes q (by
        have h := (le_max_right h₂.cutoff (h₁.cutoff + 1)).trans hj
        omega)
      exact hQ.isZero_X₂ (hleft.eq_of_src _ _) (hright.eq_of_tgt _ _)

/-- The right data retain the one-degree shift of the left cutoff. -/
@[simp]
theorem ofExactRight_cutoff (h₁ : FiniteTorData R S.X₁ N)
    (h₂ : FiniteTorData R S.X₂ N) :
    (ofExactRight R N hS h₁ h₂).cutoff = max h₂.cutoff (h₁.cutoff + 1) :=
  rfl

end CategoryTheory.FiniteTorData
