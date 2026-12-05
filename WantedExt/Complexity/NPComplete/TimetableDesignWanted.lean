/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TIMETABLE DESIGN is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS19] TIMETABLE
DESIGN;
S. Even, A. Itai, and A. Shamir, "On the complexity of timetable and
multicommodity flow problems", SIAM Journal on Computing 5 (1976), 691-703,
doi:10.1137/0205048.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TimetableDesignDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TimetableDesign

/-!
# TIMETABLE DESIGN is NP-complete

INSTANCE: a set `H` of "work periods", a set `C` of "craftsmen", a set `T` of "tasks", a
subset `A(c) ⊆ H` of "available hours" for each craftsman `c ∈ C`, a subset `A(t) ⊆ H` of
"available hours" for each task `t ∈ T`, and, for each pair `(c, t) ∈ C × T`, a number
`R(c, t) ∈ ℤ₀⁺` of "required work periods".
QUESTION: is there a timetable for completing all the tasks, i.e., a function
`f : C × T × H → {0, 1}` (where `f(c, t, h) = 1` means that craftsman `c` works on task `t`
during period `h`) such that (1) `f(c, t, h) = 1` only if `h ∈ A(c) ∩ A(t)`, (2) for each
`h ∈ H` and `c ∈ C` there is at most one `t ∈ T` for which `f(c, t, h) = 1`, (3) for each
`h ∈ H` and `t ∈ T` there is at most one `c ∈ C` for which `f(c, t, h) = 1`, and (4) for each
pair `(c, t) ∈ C × T` there are exactly `R(c, t)` values of `h` for which `f(c, t, h) = 1`?

The sets are `H = Fin |H|`, `C = Fin |C|` and `T = Fin |T|`, and `{0, 1}` is `Bool`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **TIMETABLE DESIGN belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted timetableDesign_mem_NP :
    timetableDesignDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to TIMETABLE DESIGN.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS19]; Even, Itai, and Shamir
(1976). -/
public theorem_wanted satDec_polyManyOneRed_timetableDesign :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec timetableDesignDec

end MetaMathlibExt.Complexity.NPComplete.TimetableDesign
