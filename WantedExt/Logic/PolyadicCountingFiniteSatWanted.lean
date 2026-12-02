/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.PolyadicCounting
public import CSLibExt.Computability.Decidability.Basic

/-!
# Finite satisfiability for monadic logic with polyadic counting

The syntax has equality and unary predicate symbols, but its cardinality comparisons can count
ordered tuples of arbitrary finite arity. This is the finite-model problem, not satisfiability
in unrestricted structures or the comparison of two unary set sizes alone.
-/

public section

namespace Cslib.Logic.PolyadicCounting

/-- No multi-stack machine decides the fixed set of formula codes that have a finite nonempty
model and a satisfying assignment. J. van Benthem and T. Icard, *Interleaving logic and counting*,
§5.1, Proposition 4, arXiv:2507.05219v1, p. 27. -/
public theorem_wanted not_tm2Decidable_finiteSatCodes :
  ¬ Cslib.Decidability.TM2Decidable (· ∈ finiteSatCodes)

/-- The fixed codes of closed sentences true in every nonempty finite model are not computably
enumerable. Van Benthem and Icard, §5.1, p. 27, the observation immediately before Proposition 5.
This is non-recognizability, not just the absence of a total decision procedure. -/
public theorem_wanted not_tm2Recognizable_finiteValidCodes :
  ¬ Cslib.Decidability.TM2Recognizable (· ∈ finiteValidCodes)

end Cslib.Logic.PolyadicCounting
