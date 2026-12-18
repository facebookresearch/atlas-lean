/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

namespace WantedExt.GroupTheory.SymmetricGroupSemidirectProductWanted

/-- **The symmetric group is the semidirect product of the alternating group and a
transposition.** Let $n \ge 2$, let $S_n$ be the symmetric group on $\{0, \dots, n-1\}$ and
$A_n$ its alternating subgroup, and let $\tau \in S_n$ be a transposition. Then $A_n$ is
normal in $S_n$, $A_n \{1, \tau\} = S_n$ and $A_n \cap \{1, \tau\} = \{1\}$, and the map
$(\sigma, t) \mapsto \sigma t$ is an isomorphism
$$A_n \rtimes_\varphi \{1, \tau\} \to S_n,$$
where $\varphi \colon \{1, \tau\} \to \operatorname{Aut}(A_n)$ is conjugation,
$\varphi(t)(\sigma) = t \sigma t^{-1}$.

Sources: K. Conrad, *Semidirect products*, Theorem 4.1 and Example 4.2, p. 7;
Example 11.3, p. 23. J. S. Milne, *Group Theory*, v4.01, 1.19, p. 15; Definition 3.8 and
(15), p. 46; Example 3.9(b), p. 47; Example 4.29 and Proposition 4.30, pp. 67–68.
F. M. Goodman, *Algebra: Abstract and Concrete*, ed. 2.6, §3.2, Corollary 3.2.5 and
proof, pp. 161–162. -/
public theorem_wanted symmetricGroup_semidirectProduct {n : ℕ} (hn : 2 ≤ n)
    (τ : Equiv.Perm (Fin n)) (hτ : τ.IsSwap) :
    (alternatingGroup (Fin n)).Normal ∧
    alternatingGroup (Fin n) ⊔ Subgroup.zpowers τ = ⊤ ∧
    alternatingGroup (Fin n) ⊓ Subgroup.zpowers τ = ⊥ ∧
    ∃ φ : ↥(Subgroup.zpowers τ) →* MulAut ↥(alternatingGroup (Fin n)),
      (∀ (t : ↥(Subgroup.zpowers τ)) (σ : ↥(alternatingGroup (Fin n))),
        ↑(φ t σ) = MulAut.conj (↑t : Equiv.Perm (Fin n)) (↑σ : Equiv.Perm (Fin n))) ∧
      ∃ e : ↥(alternatingGroup (Fin n)) ⋊[φ] ↥(Subgroup.zpowers τ) ≃* Equiv.Perm (Fin n),
        ∀ x, e x = ↑x.left * ↑x.right

end WantedExt.GroupTheory.SymmetricGroupSemidirectProductWanted
