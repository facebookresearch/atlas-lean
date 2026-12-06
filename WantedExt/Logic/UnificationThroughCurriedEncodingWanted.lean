/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Unification.Ranked

@[expose] public section

namespace Cslib.Logic.UnificationThroughCurriedEncodingWanted

open Cslib.Unification Cslib.Unification.FirstOrderTerms

universe u v

/-- **Unification through the curried encoding.** The encoding of ranked first-order terms
is injective and commutes with simultaneous substitution. A ranked substitution solves a
finite list of equations exactly when its pointwise encoding unifies the encoded equations.
A successful Martelli–Montanari run decodes to a ranked most general unifier; every ranked
solution factors through it using itself as the substitution, at every variable. The returned
binary substitution is the encoding of the decoded substitution on all variables. Failure
implies that the ranked equations have no unifier. Decidable equality of function symbols
is required to run the algorithm; the signature need not be finite or nonempty.

Source: ATLAS wiki, "Unification of ranked terms through the curried encoding"
(https://facebookresearch.github.io/atlas-lean/), for the currying and transfer argument;
A. Martelli and U. Montanari, "An efficient unification algorithm", ACM Transactions on
Programming Languages and Systems 4(2):258–282, 1982, Introduction, for first-order
unification and most general unifiers, doi:10.1145/357162.357169. -/
public theorem_wanted unification_through_curried_encoding
    (L : FirstOrder.Language.{u, v}) [∀ n, DecidableEq (L.Functions n)] :
    (Function.Injective (@encode L) ∧
      ∀ (t : L.Term ℕ) (σ : Substitution L),
        encode (t.subst σ) = (encode t).subst (encodeSubst σ)) ∧
    (∀ (σ : Substitution L) (E : System L), Solves σ E ↔
      Unifies (encodeSubst σ) (encodeSystem E)) ∧
    ∀ E : System L,
      (∀ θ : Subst (Symbol L), unify (encodeSystem E) = some θ →
        ∃ τ : Substitution L, encodeSubst τ = θ ∧ Solves τ E ∧
          ∀ σ : Substitution L, Solves σ E → ∀ x, σ x = (τ x).subst σ) ∧
      (unify (encodeSystem E) = none → ∀ σ : Substitution L, ¬ Solves σ E)

end Cslib.Logic.UnificationThroughCurriedEncodingWanted
