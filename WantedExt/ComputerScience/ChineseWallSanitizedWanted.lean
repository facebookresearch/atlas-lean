/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.AccessControl.ChineseWall

public section

namespace Cslib.Security.AccessControl.ChineseWall

/-- **Sanitized information and the Chinese Wall star-property.** Fix company-dataset and
conflict-class labels satisfying the basic model's dataset-to-class condition. The distinguished
dataset `y₀` has its own class `x₀`: an object has dataset `y₀` if and only if it has class `x₀`.
Construct predicates identifying sanitized objects exactly by dataset `y₀`, unsanitized objects
exactly by a different dataset, and permitted writes in the resulting history `N'`.

A subject `u` may write to `b` if and only if `N' u b = true` and there is no object `a` with
`N' u a = true` that `u` can currently read and whose dataset differs from both the dataset of
`b` and `y₀`. Current readability means that the existing `model` admits a grant transition
from `N'` for `(u, a)`. Thus every such readable, previously accessed object is in the target's
dataset or is sanitized. No finiteness assumptions or write-history update rule are imposed.

Source: David F. C. Brewer and Michael J. Nash, "The Chinese Wall security policy",
Proceedings of the 1989 IEEE Symposium on Security and Privacy, pp. 206–214, Annex A,
"Sanitized information", p. 213, Definition 2 and Axioms 5–6.
https://cgi.cse.unsw.edu.au/~meyden/3441/brewernash.pdf -/
def_wanted sanitizedWriteAccess {Subject Object ConflictClass Dataset : Type*}
    (coi : Object → ConflictClass) (company : Object → Dataset)
    (sameClass : coi.FactorsThrough company) (y₀ : Dataset) (x₀ : ConflictClass)
    (sanitizedClass : ∀ a, company a = y₀ ↔ coi a = x₀) :
    Σ sanitized : Object → Prop, Σ unsanitized : Object → Prop,
      {canWrite : (Subject → Object → Bool) → Subject → Object → Prop //
        (∀ a, sanitized a ↔ company a = y₀) ∧
        (∀ a, unsanitized a ↔ company a ≠ y₀) ∧
        ∀ (N' : Subject → Object → Bool) (u : Subject) (b : Object),
          canWrite N' u b ↔ N' u b = true ∧
            ¬∃ a, N' u a = true ∧
              (∃ N'', (model Subject coi company sameClass).2.Tr N' (u, a, true) N'') ∧
              company a ≠ company b ∧ company a ≠ y₀}

end Cslib.Security.AccessControl.ChineseWall
