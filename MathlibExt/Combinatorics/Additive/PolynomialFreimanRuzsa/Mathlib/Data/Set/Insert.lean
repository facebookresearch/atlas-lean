/-
Copyright: neither this file nor the license of its source project names a copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: the contributors to the PFR project (https://github.com/teorth/pfr).
-/

/-
Source port of `PFR/Mathlib/Data/Set/Insert.lean` from the PFR project
(https://github.com/teorth/pfr), commit 54dc86a9c2eb28daf5b9f7593205cdc12345f27c.
Modifications: change import paths, from `PFR.` to
`MathlibExt.Combinatorics.Additive.PolynomialFreimanRuzsa.`.
-/

module

public import Mathlib.Data.Set.Insert

public section

namespace Set
variable {α : Type*} {s t : Set α}

-- TODO: Rename `inter_singleton_eq_empty` to `inter_singleton_eq_empty_iff`
@[simp] alias ⟨_, inter_singleton_eq_empty'⟩ := inter_singleton_eq_empty

-- TODO: Rename `singleton_inter_eq_empty` to `singleton_inter_eq_empty_iff`
@[simp] alias ⟨_, singleton_inter_eq_empty'⟩ := singleton_inter_eq_empty

end Set
