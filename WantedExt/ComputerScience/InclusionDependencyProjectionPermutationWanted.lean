/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.InclusionDependencies

@[expose] public section

namespace Cslib.Databases

/-- **Projection and permutation of an inclusion dependency.** If an instance satisfies
`d`, it satisfies the inclusion dependency obtained by selecting the same ordered positions
on both sides. The embedding `j` prevents repetition but need not preserve order, so columns
may be dropped and reordered. The source and target relations remain unchanged.

This includes `k = 0`: an inhabited source extent still requires a target row, as in
`IND.holdsIn_iff_exists_row`; the original target witness agrees at every selected position.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley,
1995, rule IND2 following Definition 9.1.1, p. 193. -/
public theorem_wanted IND.holdsIn_projection_permutation {S : RelationalSchema} {V : Type*}
    {d : IND S} {I : S.Instance V} (h : d.HoldsIn I) {k : ℕ}
    (j : Fin k ↪ Fin d.arity) :
    (IND.mk d.source d.target k (j.trans d.lhs) (j.trans d.rhs)).HoldsIn I

end Cslib.Databases
