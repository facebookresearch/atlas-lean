/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Schützenberger's theorem, converse direction: aperiodic syntactic monoid implies star-free

Source: Schützenberger, "On finite monoids having only trivial subgroups",
Information and Control 8 (1965), 190-194.
Source: Pin, "Mathematical Foundations of Automata Theory", Chapter X, Theorem X.2.1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.Congruences.Varieties
public import Cslib.Computability.Languages.RegularLanguage

@[expose] public section

namespace Cslib.Language.SchutzenbergerConverseWanted

open scoped Computability

/-!
# Schützenberger's theorem, converse direction

A regular language over a finite alphabet whose syntactic monoid is aperiodic is
star-free: it can be built from the empty language and singletons by Boolean operations
and concatenation, with no Kleene star. The finite-alphabet hypothesis is essential and
sharp, as in the classical theorem. Without it the statement is false: over an infinite
alphabet, the language of all length-one words is regular with the aperiodic three-element
truncated-length syntactic monoid, but no `IsStarFree` derivation denotes it, since
every finite derivation mentions only finitely many letters and, on words using fresh
letters, the derived language is either empty or universal, unlike the length-one
language. This is the converse of the proved forward direction
`IsStarFree.aperiodic_syntacticMonoid` in
`CSLibExt/Computability/Languages/Congruences/Varieties.lean`. The classical proof goes
through the decomposition of aperiodic monoids into wreath products of the two-element
monoid `U₁` (Krohn-Rhodes theory for aperiodic monoids) and is recorded here as wanted.
-/

/-- **Schützenberger's theorem, converse direction: aperiodic syntactic monoid implies
star-free.** Source: Schützenberger, "On finite monoids having only trivial subgroups",
Information and Control 8 (1965), 190-194. -/
public theorem_wanted schutzenberger_converse {Symbol : Type} [Finite Symbol]
    {L : Language Symbol} (hL : L.IsRegular) (h : IsAperiodic (SyntacticMonoid L)) :
    IsStarFree L

end Cslib.Language.SchutzenbergerConverseWanted
