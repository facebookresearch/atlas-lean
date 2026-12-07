/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.Resolution

/-! # Soundness of first-order binary resolution and factoring -/

@[expose] public section

set_option autoImplicit false

namespace Cslib.FirstOrderResolution

open FirstOrder
open Cslib.Unification.FirstOrderTerms (Substitution)

universe u v w

variable {L : Language.{u, v}}

/-- **Soundness of first-order binary resolution and factoring.** In every nonempty structure,
if standardized-apart clauses `C ∨ a` and `D ∨ ¬b` both hold universally, then their binary
resolvent `σ(C ∨ D)` holds universally whenever `σ` is an MGU of `a` and `b`. If two literal
occurrences of a universally true clause have the same sign and `σ` is an MGU of their atoms,
the factor obtained by dropping one of them and applying `σ` is universally true. Consequently,
a set of clauses from which the empty clause is derivable by these rules and variable renaming
has no nonempty model. This is soundness, not refutational completeness.

Sources: U. Waldmann, *Automated Reasoning*, 2019/20, §3.11, Proposition 3.32;
J. A. Robinson, *A machine-oriented logic based on the resolution principle*, JACM 12(1), 1965;
M. Fitting, *First-Order Logic and Automated Theorem Proving*, 2nd ed., Springer, 1996. -/
theorem_wanted binaryResolutionAndFactoring_sound (M : Type w) [L.Structure M] [Nonempty M] :
    (∀ (C D : Clause L) (a b : Atom L) (σ : Substitution L),
      Apart C D a b → a.IsMGU b σ →
      Clause.ValidIn M ((true, a) :: C) → Clause.ValidIn M ((false, b) :: D) →
      Clause.ValidIn M (substClause σ (C ++ D))) ∧
    (∀ (C : Clause L) (a b : Atom L) (sign : Bool) (σ : Substitution L),
      a.IsMGU b σ → Clause.ValidIn M ((sign, a) :: (sign, b) :: C) →
      Clause.ValidIn M (substClause σ ((sign, a) :: C))) ∧
    ∀ S : Set (Clause L), Derivable S [] → ¬ ∀ C ∈ S, Clause.ValidIn M C

end Cslib.FirstOrderResolution
