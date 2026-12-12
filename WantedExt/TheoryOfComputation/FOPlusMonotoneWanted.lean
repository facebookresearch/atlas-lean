/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.PositiveFO

/-!
# Positive first-order logic on words: definable languages
-/

@[expose] public section

namespace Cslib.Logic.FOPlusMonotoneWanted

open Cslib.Logic.PositiveFO

/-- Every `FO⁺`-definable language over a finite ordered alphabet is monotone and
first-order definable.
Source: Denis Kuperberg, "Positive First-order Logic on Words and Graphs", Logical Methods
in Computer Science 19(3), 2023, paper 7, doi:10.46298/lmcs-19(3:7)2023; numbering of
arXiv:2201.11619v5: Section 2 (ordered alphabets, monotone languages), Section 3.1
(syntax and semantics of `FO⁺`), Lemma 3.5 (Section 3.2: "FO⁺ can only define monotone
languages") and Section 1 (first-order definability). (not read; unverified) -/
public theorem_wanted foPlus_definable_monotone {A : Type*} [PartialOrder A] [Finite A]
    (L : Language A) (hL : IsFOPlusDefinable L) : IsMonotone L ∧ IsFODefinable L

end Cslib.Logic.FOPlusMonotoneWanted
