/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.InclusionDependencyCompleteness

/-!
# Finite completeness of inclusion dependencies
-/

namespace Cslib.Databases.IND

/-- **Finite completeness of the inclusion dependency rules.** Over a finite relational schema
and a countably infinite value domain, if every finite instance satisfying the inclusion
dependencies in `F` satisfies `σ`, then `σ` has a finite derivation from `F`. The rules are
hypotheses from `F`, reflexive inclusion (IND1), common injective selection and reordering of
positions (IND2), and transitive composition with identical middle projections (IND3), as
encoded by `Derives`. The set `F` is arbitrary and arity zero is included.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
Theorem 9.1.3 and its completeness proof, pp. 193–195; proof of Theorem 9.2.3, p. 199,
https://webdam.di.ens.fr/Alice/pdfs/all.pdf. -/
public theorem_wanted finite_completeness {S : RelationalSchema} {V : Type*}
    (hV : Nonempty (ℕ ≃ V)) (F : Set (IND S)) (σ : IND S)
    (h : Dependency.FinitelyImplies V (Dependency.inclusion '' F) (.inclusion σ)) :
    Derives F σ

end Cslib.Databases.IND
