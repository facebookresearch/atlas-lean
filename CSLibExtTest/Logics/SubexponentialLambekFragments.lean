/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SubexponentialLambekFragments

open Cslib.SubexponentialLambek

variable {I Atom : Type*} [Preorder I] [Finite I]

-- SLC allows an empty antecedent and a subexponential nested in a division.
example (S : Signature I) (s : I) (a : Atom) :
    SLC S [] (.under (.bang s (.atom a)) (.bang s (.atom a))) := by
  apply (slc_conservative S (by simp [SequentInFragment, Formula.InFragment])).2
  exact Derivable.underR (Derivable.ax _)

-- Unit-right is admitted in SLC¹ but not in the language of SLC.
example (S : Signature I) : SLCOne S [] (.unit : Formula I Atom) :=
  (slcOne_conservative S (by simp [SequentInFragment, Formula.InFragment])).2 Derivable.unitR

example (S : Signature I) : ¬ SLC S [] (.unit : Formula I Atom) := by
  intro h
  have h' := h.1.2
  simp [Formula.InFragment] at h'

-- A bang does not conceal an additive connective from the fragment check.
example (f : MultiplicativeFragment) (s : I) (a : Atom) :
    ¬ (Formula.bang s (.meet (.atom a) (.atom a))).InFragment f := by
  simp [Formula.InFragment]
