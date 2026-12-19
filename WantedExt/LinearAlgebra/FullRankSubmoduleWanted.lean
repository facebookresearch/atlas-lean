/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.PrincipalIdealDomain
public import MathlibExt.LinearAlgebra.SmithNormalForm

@[expose] public section

namespace WantedExt.LinearAlgebra.FullRankSubmoduleWanted

/-- **Full-rank submodules have torsion quotients.** Let `R` be a principal ideal domain and `M`
a finitely generated free `R`-module. A submodule `N` of `M` has the same rank as `M` if and
only if the quotient `M ⧸ N` is torsion: every coset is annihilated by some nonzero scalar
of `R`.

Source: K. Conrad, *Modules over a PID*, Corollary 2.16
(<https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf>). -/
public theorem_wanted full_rank_submodule_iff_torsion_quotient
    {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (N : Submodule R M) :
    Module.finrank R ↥N = Module.finrank R M ↔ Module.IsTorsion R (M ⧸ N)

end WantedExt.LinearAlgebra.FullRankSubmoduleWanted
