/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Groups of order $4q$ for an odd prime $q > 3$

For a prime $q > 3$, every group of order $4q$ is isomorphic to one of an explicit
list of direct and semidirect products of cyclic groups, and the groups on each
list are pairwise nonisomorphic: four groups when $q \equiv 3 \pmod 4$ and five
groups when $q \equiv 1 \pmod 4$.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

namespace MathlibExt.GroupTheory.GroupsOfOrderFourQWanted

/-!
Source: H. Dietrich, B. Eick and X. Pan, Groups whose orders factorise into at most four primes,
J. Symbolic Comput. 108 (2022), 23-40 (arXiv:2012.02933), §2.1, Theorem 2.1(a); §2.2, Theorem 2.2,
Notation 2.3 and Table 1; §3.4 with $p = 2$ and $q > 3$; K. Conrad, Semidirect products,
Theorem 7.1; J. S. Milne, Group Theory, version 4.01, Lemma 3.18.
-/

/-- **Groups of order $4q$ (statement).** For every prime $q > 3$, with $C_n$ the cyclic
group $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$, there exist groups $N_1$, $N_2$ and
actions $\varphi_1 : C_4 \to \mathrm{Aut}(C_q)$ and
$\varphi_2 : C_2 \times C_2 \to \mathrm{Aut}(C_q)$ such that a generator of $C_4$ acts on $C_q$
by inversion, each of $(1, 0)$ and $(0, 1)$ acts on $C_q$ by inversion while $(1, 1)$ acts
trivially, $N_1 \cong C_q \rtimes_{\varphi_1} C_4$,
$N_2 \cong C_q \rtimes_{\varphi_2} (C_2 \times C_2)$, the direct products $C_q \times C_4$ and
$C_q \times (C_2 \times C_2)$ are abelian, and $N_1$ and $N_2$ are nonabelian, each listed
group of order $4q$; if $q \equiv 3 \pmod 4$ then every group of order $4q$ is isomorphic to one
of these four groups, which are pairwise nonisomorphic; if $q \equiv 1 \pmod 4$ then there
further exist a group $N_3$ and $\varphi_3 : C_4 \to \mathrm{Aut}(C_q)$ with a generator of $C_4$
acting by $x \mapsto x^z$ for an integer $z$ with $z^2 \equiv -1 \pmod q$,
$N_3 \cong C_q \rtimes_{\varphi_3} C_4$ nonabelian of order $4q$, and every group of order $4q$
is isomorphic to one of these five groups, which are pairwise nonisomorphic. -/
def groupsOfOrderFourQ : Prop :=
  ∀ (q : ℕ), Nat.Prime q → 3 < q →
    ∃ (N1 N2 : Type) (_ : Group N1) (_ : Group N2)
      (φ1 : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod q)))
      (φ2 : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →*
        MulAut (Multiplicative (ZMod q))),
      (∃ g : Multiplicative (ZMod 4), orderOf g = 4 ∧
        ∀ y : Multiplicative (ZMod q), φ1 g y = y⁻¹) ∧
      (∀ y : Multiplicative (ZMod q),
        φ2 (Multiplicative.ofAdd 1, 1) y = y⁻¹) ∧
      (∀ y : Multiplicative (ZMod q),
        φ2 (1, Multiplicative.ofAdd 1) y = y⁻¹) ∧
      (∀ y : Multiplicative (ZMod q),
        φ2 (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) y = y) ∧
      Nonempty (N1 ≃* SemidirectProduct (Multiplicative (ZMod q))
        (Multiplicative (ZMod 4)) φ1) ∧
      Nonempty (N2 ≃* SemidirectProduct (Multiplicative (ZMod q))
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) φ2) ∧
      (∀ x y : Multiplicative (ZMod q) × Multiplicative (ZMod 4), x * y = y * x) ∧
      (∀ x y : Multiplicative (ZMod q) ×
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)), x * y = y * x) ∧
      (Nat.card (Multiplicative (ZMod q) × Multiplicative (ZMod 4)) = 4 * q) ∧
      (Nat.card (Multiplicative (ZMod q) ×
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) = 4 * q) ∧
      (∃ x y : N1, x * y ≠ y * x) ∧
      (∃ x y : N2, x * y ≠ y * x) ∧
      (Nat.card N1 = 4 * q) ∧
      (Nat.card N2 = 4 * q) ∧
      (q ≡ 3 [MOD 4] →
        (∀ (G : Type) [Group G], Nat.card G = 4 * q →
          Nonempty (G ≃* (Multiplicative (ZMod q) × Multiplicative (ZMod 4))) ∨
          Nonempty (G ≃* (Multiplicative (ZMod q) ×
            (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))) ∨
          Nonempty (G ≃* N1) ∨ Nonempty (G ≃* N2)) ∧
        ¬ Nonempty ((Multiplicative (ZMod q) × Multiplicative (ZMod 4)) ≃*
          (Multiplicative (ZMod q) ×
            (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))) ∧
        ¬ Nonempty ((Multiplicative (ZMod q) × Multiplicative (ZMod 4)) ≃* N1) ∧
        ¬ Nonempty ((Multiplicative (ZMod q) × Multiplicative (ZMod 4)) ≃* N2) ∧
        ¬ Nonempty ((Multiplicative (ZMod q) ×
          (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ≃* N1) ∧
        ¬ Nonempty ((Multiplicative (ZMod q) ×
          (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ≃* N2) ∧
        ¬ Nonempty (N1 ≃* N2)) ∧
      (q ≡ 1 [MOD 4] →
        ∃ (N3 : Type) (_ : Group N3)
          (φ3 : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod q))),
          (∃ (g : Multiplicative (ZMod 4)) (z : ℤ), orderOf g = 4 ∧
            ((z : ZMod q) ^ 2 = -1) ∧
            ∀ y : Multiplicative (ZMod q), φ3 g y = y ^ z) ∧
          Nonempty (N3 ≃* SemidirectProduct (Multiplicative (ZMod q))
            (Multiplicative (ZMod 4)) φ3) ∧
          (∃ x y : N3, x * y ≠ y * x) ∧
          (Nat.card N3 = 4 * q) ∧
          (∀ (G : Type) [Group G], Nat.card G = 4 * q →
            Nonempty (G ≃* (Multiplicative (ZMod q) × Multiplicative (ZMod 4))) ∨
            Nonempty (G ≃* (Multiplicative (ZMod q) ×
              (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))) ∨
            Nonempty (G ≃* N1) ∨ Nonempty (G ≃* N2) ∨ Nonempty (G ≃* N3)) ∧
          ¬ Nonempty ((Multiplicative (ZMod q) × Multiplicative (ZMod 4)) ≃*
            (Multiplicative (ZMod q) ×
              (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))) ∧
          ¬ Nonempty ((Multiplicative (ZMod q) × Multiplicative (ZMod 4)) ≃* N1) ∧
          ¬ Nonempty ((Multiplicative (ZMod q) × Multiplicative (ZMod 4)) ≃* N2) ∧
          ¬ Nonempty ((Multiplicative (ZMod q) × Multiplicative (ZMod 4)) ≃* N3) ∧
          ¬ Nonempty ((Multiplicative (ZMod q) ×
            (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ≃* N1) ∧
          ¬ Nonempty ((Multiplicative (ZMod q) ×
            (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ≃* N2) ∧
          ¬ Nonempty ((Multiplicative (ZMod q) ×
            (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ≃* N3) ∧
          ¬ Nonempty (N1 ≃* N2) ∧
          ¬ Nonempty (N1 ≃* N3) ∧
          ¬ Nonempty (N2 ≃* N3))

/--
**Groups of order $4q$ for an odd prime $q > 3$.** For every prime $q > 3$, with $C_n$ the
cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$, there exist groups $N_1$, $N_2$
and actions $\varphi_1 : C_4 \to \mathrm{Aut}(C_q)$ and
$\varphi_2 : C_2 \times C_2 \to \mathrm{Aut}(C_q)$ such that a generator of $C_4$ acts on $C_q$
by inversion, each of $(1, 0)$ and $(0, 1)$ acts on $C_q$ by inversion while $(1, 1)$ acts
trivially, $N_1 \cong C_q \rtimes_{\varphi_1} C_4$,
$N_2 \cong C_q \rtimes_{\varphi_2} (C_2 \times C_2)$, the direct products $C_q \times C_4$ and
$C_q \times (C_2 \times C_2)$ are abelian, and $N_1$ and $N_2$ are nonabelian, each listed
group of order $4q$; if $q \equiv 3 \pmod 4$ then every group of order $4q$ is isomorphic to one
of these four groups, which are pairwise nonisomorphic; if $q \equiv 1 \pmod 4$ then there
further exist a group $N_3$ and $\varphi_3 : C_4 \to \mathrm{Aut}(C_q)$ with a generator of $C_4$
acting by $x \mapsto x^z$ for an integer $z$ with $z^2 \equiv -1 \pmod q$,
$N_3 \cong C_q \rtimes_{\varphi_3} C_4$ nonabelian of order $4q$, and every group of order $4q$
is isomorphic to one of these five groups, which are pairwise nonisomorphic.

Source: H. Dietrich, B. Eick and X. Pan, Groups whose orders factorise into at most four primes,
J. Symbolic Comput. 108 (2022), 23-40 (arXiv:2012.02933), §2.1, Theorem 2.1(a); §2.2, Theorem 2.2,
Notation 2.3 and Table 1; §3.4 with $p = 2$ and $q > 3$; K. Conrad, Semidirect products,
Theorem 7.1; J. S. Milne, Group Theory, version 4.01, Lemma 3.18.
-/
public theorem_wanted groupsOfOrderFourQ_holds : groupsOfOrderFourQ

end MathlibExt.GroupTheory.GroupsOfOrderFourQWanted
