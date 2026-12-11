/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.DirectedFigure
public import Mathlib.Basic.Real.Basic

/-! # The open-half-plane characterization of two-sided directed figure codes -/

namespace Cslib.DirectedFigure

/-- **Open-half-plane characterization of two-sided codes.** For a code `X` over a finite
nonempty alphabet, `X` is two-sided if and only if no open half-plane bounded by a line through
the origin contains all its translation vectors. Such a half-plane consists of the vectors
whose scalar product with a nonzero real normal `n` is strictly positive. The hypothesis `_hX`
restricts the characterization to codes; without it the right-hand condition can hold for a
set that is not a code.

Source: W. Moczurad, *Decidability of multiset, set and numerically decipherable directed figure
codes*, DMTCS 19(1) (2017), paper 11, doi:10.23638/DMTCS-19-1-11 (arXiv:1604.02167v3), §3,
the geometric characterization following Definition 9. -/
public theorem_wanted isTwoSided_iff_no_open_halfPlane {α : Type*} [Finite α] [Nonempty α]
    (X : Finset (UpToTranslation α)) (_hX : IsCode X) :
    IsTwoSided X ↔ ¬ ∃ n : ℝ × ℝ, n ≠ 0 ∧ ∀ x ∈ X,
      0 < n.1 * (x.translationVector.1 : ℝ) + n.2 * (x.translationVector.2 : ℝ)

end Cslib.DirectedFigure
