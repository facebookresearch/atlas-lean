/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM DISJUNCTIVE NORMAL FORM is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO9] MINIMUM
DISJUNCTIVE NORMAL FORM;
J. F. Gimpel, "A method of producing a Boolean function having an arbitrarily
prescribed prime implicant table", IEEE Transactions on Electronic Computers
EC-14 (1965), 485-488, doi:10.1109/PGEC.1965.264175;
E. Allender, L. Hellerstein, P. McCabe, T. Pitassi, and M. Saks, "Minimizing
disjunctive normal form formulas and AC⁰ circuits given a truth table", SIAM
Journal on Computing 38 (2008), 63-84, doi:10.1137/060664537.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalFormDefs
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm

/-!
# MINIMUM DISJUNCTIVE NORMAL FORM is NP-complete

INSTANCE: a set `U = {u₁, …, uₙ}` of variables, a set `A ⊆ {T, F}ⁿ` of truth assignments, and
a positive integer `K`. QUESTION: is there a disjunctive normal form expression `E` over `U`,
having no more than `K` disjuncts, which is true for precisely those truth assignments in `A`,
and no others?

Variables are `u₀, …, u_{n-1}`; a truth assignment is a list of `n` Booleans, and `A` is given
explicitly as a list of such lists (Allender et al. call this the `A` version, `Min-DNF(A)`). A
DNF expression is a list of disjuncts, each a list of literals `(x, b)` (`uₓ` if `b`, `¬uₓ`
otherwise); its truth value is the repository's existing DNF semantics
`MetaMathlibExt.Complexity.KeyTheorems.KarpLuby.dnfSat` (some disjunct has every literal
`(x, b)` with `σ x = b`), evaluated at `σ x = a.getD x false` for an assignment `a`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MINIMUM DISJUNCTIVE NORMAL FORM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted minimumDisjunctiveNormalForm_mem_NP :
    minimumDisjunctiveNormalFormDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MINIMUM DISJUNCTIVE NORMAL FORM.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [LO9]; Gimpel (1965); Allender,
Hellerstein, McCabe, Pitassi, and Saks (2008). -/
public theorem_wanted satDec_polyManyOneRed_minimumDisjunctiveNormalForm :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumDisjunctiveNormalFormDec

end MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm
