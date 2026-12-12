/-
Copyright: neither this file nor the license of its source project names a copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: the contributors to the PFR project (https://github.com/teorth/pfr).
-/

/-
Source port of `PFR/ForMathlib/Pair.lean` from the PFR project
(https://github.com/teorth/pfr), commit 54dc86a9c2eb28daf5b9f7593205cdc12345f27c.
Modifications: change import paths, from `PFR.` to
`MathlibExt.Combinatorics.Additive.PolynomialFreimanRuzsa.`.
-/

module

public import Mathlib.Util.Notation3
public import Mathlib.Tactic.Basic

public section

/-- The pair of two random variables -/
abbrev prod {Ω S T : Type*} (X : Ω → S) (Y : Ω → T) (ω : Ω) : S × T := (X ω, Y ω)

@[inherit_doc prod] notation3:100 "⟨" X ", " Y "⟩" => prod X Y

@[simp]
lemma prod_eq {Ω S T : Type*} {X : Ω → S} {Y : Ω → T} {ω : Ω} :
    (⟨ X, Y ⟩ : Ω → S × T) ω = (X ω, Y ω) := rfl
