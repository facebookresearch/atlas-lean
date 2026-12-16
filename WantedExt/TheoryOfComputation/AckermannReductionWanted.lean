/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Ackermann's reduction from uninterpreted functions to equality logic
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.AckermannReduction

@[expose] public section

namespace Cslib.Logic.AckermannWanted

open FirstOrder FirstOrder.Language Cslib.Logic.Ackermann

/-- **Ackermann's reduction from uninterpreted functions to equality logic**: let `φ` be a
quantifier-free formula of equality logic with uninterpreted functions (`UFFormula`), whose
terms are the terms `L.Term α` of a first-order language `L`. Let `φ^flat` (`UFFormula.flat`)
be the formula of pure equality logic obtained by replacing every application by a fresh
variable, and let the constraints (`UFFormula.ackermannConstraints`) be the
functional-consistency implications `(⋀ᵢ s'ᵢ = t'ᵢ) → c = c'` for every ordered pair of
applications of the same function symbol, where `s'ᵢ` and `t'ᵢ` are the flattened arguments
and `c`, `c'` the fresh variables of the two applications. Then `φ` is valid exactly when the
implication from the conjunction of all the constraints to `φ^flat` is valid, and `φ^flat`
together with the constraints is satisfiable exactly when `φ` is. Domains are nonempty, as is
standard.
Sources: D. Kroening and O. Strichman, Decision Procedures: An Algorithmic Point of
View, 2nd ed., Springer, 2016, Chapter 4 (Equality Logic and Uninterpreted Functions);
R. E. Bryant, S. German and M. N. Velev, "Processor verification using efficient reductions
of the logic of uninterpreted functions to propositional logic", ACM Transactions on
Computational Logic 2(1):93-134, 2001, Section 4.3.1, `https://arxiv.org/abs/cs/9910014`. -/
public theorem_wanted ackermann_reduction {L : Language} [∀ n, DecidableEq (L.Functions n)]
    {α : Type} (φ : UFFormula L α) :
    (UFValid φ ↔
      EqValid (EqFormula.imp (EqFormula.conj φ.ackermannConstraints) φ.flat)) ∧
    (UFSat φ ↔
      EqSat (EqFormula.and φ.flat (EqFormula.conj φ.ackermannConstraints)))

end Cslib.Logic.AckermannWanted
