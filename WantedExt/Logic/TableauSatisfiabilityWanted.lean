/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.SemanticTableau

public section

namespace Cslib.Logic.PL.Tableau

/-- A finite set of propositional formulas is satisfiable if and only if the formulas on
some full branch of a tableau for that set are satisfiable. `Calculus.IsTableau` includes
a finite enumeration of the input set, so no separate finiteness hypothesis is needed.

Source: Uwe Waldmann, *Automated Reasoning*, winter semester 2019/20, Section 3.18,
Theorem 3.51 and its proof, p. 97,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf. -/
public theorem_wanted satisfiable_iff_exists_satisfiable_branch
    {Atom : Type*} (Γ : Set (Formula Atom)) (T : Tree Atom)
    (hT : (propositionalTableau Atom).IsTableau Γ T) :
    (∃ v : Atom → Bool, ∀ F : Formula Atom, F ∈ Γ → F.evalBool v = true) ↔
      ∃ path : Set (List Bool), T.IsBranch path ∧
        ∃ v : Atom → Bool, ∀ F : Formula Atom, T.HasOn path F → F.evalBool v = true

end Cslib.Logic.PL.Tableau
