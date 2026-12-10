/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.JInvariantHomothety

/-!
# Tests for the $j$-invariant of homothetic lattices
-/

set_option autoImplicit false

@[expose] public section

namespace JInvariantHomothetyTest

open PeriodPair

/-- A lattice and its double have the same $j$-invariant. -/
example (L : PeriodPair) : (L.scale (Units.mk0 2 two_ne_zero)).jInvariant = L.jInvariant :=
  jInvariant_scale L _

/-- $j(-1/\tau) = j(\tau)$. -/
example (τ : UpperHalfPlane) :
    (ofTau ((ModularGroup.S • τ : UpperHalfPlane) : ℂ)
        (ModularGroup.S • τ).im_pos.ne').jInvariant = (ofTau (τ : ℂ) τ.im_pos.ne').jInvariant :=
  (jInvariant_ofTau_T_and_S τ).2

#check @jInvariant_eq_of_isHomothetic
#check @jInvariant_scale
#check @jInvariant_ofTau_smul
#check @jInvariant_ofTau_T_and_S

end JInvariantHomothetyTest
