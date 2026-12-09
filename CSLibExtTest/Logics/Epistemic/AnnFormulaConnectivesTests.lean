/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Epistemic.AnnFormulaConnectives

namespace Cslib.Epistemic.AnnFormulaConnectivesTests

open Cslib.Epistemic

-- The abbreviations unfold to the language's falsity and implication.
example (φ : AnnFormula Unit (Fin 2)) : φ.neg = .imp φ .bot := rfl

example (φ ψ : AnnFormula Unit (Fin 2)) :
    φ.conj ψ = .imp (.imp φ (.imp ψ .bot)) .bot := rfl

example (φ ψ : AnnFormula Unit (Fin 2)) :
    φ.iff ψ = (AnnFormula.imp φ ψ).conj (AnnFormula.imp ψ φ) := rfl

-- A knowledge formula over the conjunction of an atom and its negation is basic.
example : (AnnFormula.know (1 : Fin 2) ((AnnFormula.atom ()).conj (AnnFormula.atom ()).neg) :
    AnnFormula Unit (Fin 2)).IsBasic :=
  ⟨⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial⟩

-- An announcement is not basic, and neither is a formula containing one.
example : ¬ (AnnFormula.announce (.atom ()) (.atom ()) : AnnFormula Unit (Fin 2)).IsBasic :=
  fun h => h

example :
    ¬ (AnnFormula.know (0 : Fin 2) (AnnFormula.announce (.atom ()) .bot) :
      AnnFormula Unit (Fin 2)).IsBasic :=
  fun h => h

end Cslib.Epistemic.AnnFormulaConnectivesTests
