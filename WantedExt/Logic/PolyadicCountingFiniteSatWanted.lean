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
# Finite satisfiability and validity for monadic logic with polyadic counting

Equality and unary predicate symbols suffice: the counting comparisons range over ordered tuples
of arbitrary finite arity. Satisfiability permits free variables; validity is a language of
closed sentences. Both problems use the same syntax codes and nonempty finite carriers.
-/

public section

namespace Cslib.Logic.PolyadicCounting

/-- **Finite satisfiability with polyadic counting is undecidable, and finite validity is not
recognizable.** No multi-stack machine decides the formula codes with a satisfying assignment in
some nonempty finite model, and no multi-stack machine recognizes the codes of closed sentences
true in every nonempty finite model. Van Benthem and Icard, *Interleaving logic and counting*,
Bull. Symb. Log. 29(4) (2023) 503–587, doi:10.1017/bsl.2023.30; numbering of
arXiv:2507.05219v1, §5.1, p. 27: Proposition 4 and the observation preceding Proposition 5. -/
public theorem_wanted finiteSat_undecidable_and_finiteValid_unrecognizable :
  (¬ Cslib.Decidability.TM2Decidable (· ∈ finiteSatCodes)) ∧
    (¬ Cslib.Decidability.TM2Recognizable (· ∈ finiteValidCodes))

end Cslib.Logic.PolyadicCounting
