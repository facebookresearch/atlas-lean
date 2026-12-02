/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.ActionLogic
public import Batteries.Util.ProofWanted

/-!
# Metatheorems for action logic

Deferred statements from S. Kuznetsov, “Action Logic is Undecidable”, §1.2
(doi:10.1145/3445810). No production result uses these declarations.
-/

@[expose] public section

namespace MathlibExt.ActionLogic

universe u

variable {V : Type u}

/-- Lindenbaum–Tarski completeness for MALC, ACT and ACTω, each with its own language, rules
and model class. Carriers in the universe of the variables suffice for the syntactic algebra. -/
public theorem_wanted complete {s : System} {Γ : List (Formula V s.hasStar)} {a} :
    Valid.{u, u} s Γ a → Derives s Γ a

/-- Cut is admissible for the infinitary calculus (Palka), not one of its constructors. -/
public theorem_wanted omega_cut {Γ Δ P : List (Formula V true)} {a c} :
    Derives .omega P a → Derives .omega (Γ ++ a :: Δ) c → Derives .omega (Γ ++ P ++ Δ) c

/-- The source's inclusion of the finitary derivability set in the infinitary one. This is a
metatheorem about derivations, not the immediate inclusion between the two semantic theories. -/
public theorem_wanted act_subset_omega {Γ : List (Formula V true)} {a} :
    Derives .act Γ a → Derives .omega Γ a

end MathlibExt.ActionLogic
