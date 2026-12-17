/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.SubexponentialLambek

@[expose] public section

namespace Cslib.SubexponentialLambek

/-- **Cut is admissible in SMALC.** For a finite preordered subexponential signature with upward
closed structural permissions and `W ∩ C ⊆ E`, if `Π ⇒ A` and `Γ, A, Δ ⇒ B` have cut-free
proofs, then `Γ, Π, Δ ⇒ B` also has a cut-free proof. Antecedents are ordered and may be empty.
This is the admissibility of the cut rule in the existing `Derivable` calculus.

Source: [M. Kanovich, S. Kuznetsov, V. Nigam and A. Scedrov,
*Subexponentials in non-commutative linear logic* (arXiv:1709.03607v1, §2, cut rule, p. 4,
and §5, Corollary 3, p. 15)][kanovich2019subexponentials]. -/
public theorem_wanted cut_admissible {I Atom : Type*} [Preorder I] [Finite I] (S : Signature I)
    {P Γ Δ : List (Formula I Atom)} {A B : Formula I Atom} :
    Derivable S.toPermissions P A → Derivable S.toPermissions (Γ ++ A :: Δ) B →
    Derivable S.toPermissions (Γ ++ P ++ Δ) B

end Cslib.SubexponentialLambek
