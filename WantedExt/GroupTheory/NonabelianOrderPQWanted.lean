/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace MathlibExt.GroupTheory.NonabelianOrderPQWanted

/-- **Nonabelian groups of order `p * q`.** Let `p < q` be primes with `p ∣ q - 1`.
Then there is a nonabelian group of order `p * q`, any two nonabelian groups of order
`p * q` are isomorphic, and every such group is a semidirect product `C_q ⋊[θ] C_p`
of cyclic groups of orders `q` and `p` for a nontrivial homomorphism
`θ : C_p →* MulAut C_q`. Moreover, for every unit `i` of `ZMod q` of multiplicative
order `p`, such a group has the presentation `⟨a, b ∣ a^p = b^q = 1, a * b * a⁻¹ = b^i⟩`,
with `a` a generator of `C_p` and `b` a generator of `C_q` (the exponent of `b` is the
least nonnegative representative `i.val`).

Nonabelian means `¬ IsMulCommutative G`; `C_n` is formalized as a group with
`IsCyclic` and `Nat.card` equal to `n`. Finiteness (`Fintype`) is supplied following
the source, which works with finite groups throughout.

Source: J. S. Milne, Group Theory, version 4.01 (2025), Example 5.14, p. 82 (using
Summary 3.5, p. 45, and Lemma 3.19, p. 50); p. 13 for the notation `C_n`,
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted nonabelian_order_pq_classification
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hdvd : p ∣ q - 1) :
    (∃ (G : Type*) (_ : Group G) (_ : Fintype G),
      Nat.card G = p * q ∧ ¬ IsMulCommutative G) ∧
    (∀ (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H],
      Nat.card G = p * q → Nat.card H = p * q →
      ¬ IsMulCommutative G → ¬ IsMulCommutative H → Nonempty (G ≃* H)) ∧
    (∀ (G : Type*) [Group G] [Fintype G],
      Nat.card G = p * q → ¬ IsMulCommutative G →
      ∃ (Cq Cp : Type*) (_ : Group Cq) (_ : Group Cp) (_ : Fintype Cq) (_ : Fintype Cp)
        (_ : IsCyclic Cq) (_ : IsCyclic Cp),
        Nat.card Cq = q ∧ Nat.card Cp = p ∧
        ∃ (θ : Cp →* MulAut Cq), θ ≠ 1 ∧ Nonempty (G ≃* (Cq ⋊[θ] Cp))) ∧
    (∀ (G : Type*) [Group G] [Fintype G],
      Nat.card G = p * q → ¬ IsMulCommutative G →
      ∀ (i : (ZMod q)ˣ), orderOf i = p →
        Nonempty (G ≃* PresentedGroup
          ({FreeGroup.of (0 : Fin 2) ^ p, FreeGroup.of (1 : Fin 2) ^ q,
            FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) *
              (FreeGroup.of (0 : Fin 2))⁻¹ *
              ((FreeGroup.of (1 : Fin 2)) ^ (i : ZMod q).val)⁻¹} :
            Set (FreeGroup (Fin 2)))))

end MathlibExt.GroupTheory.NonabelianOrderPQWanted
