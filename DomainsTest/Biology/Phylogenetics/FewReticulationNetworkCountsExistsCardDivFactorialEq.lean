/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCountsExistsCardDivFactorialEq
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nonempty three-leaf classes have at least three isomorphism classes

`DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsExistsCardDivFactorialEq.three_dvd`
extracts the odd-factor obstruction from the dyadic denominator theorem for three leaves.
`DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsExistsCardDivFactorialEq.three_le`
uses nonemptiness to give a positive lower bound on the number of classes.

## Main results

* `DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsExistsCardDivFactorialEq.three_dvd`
  a finite class of binary networks closed under leaf relabelling and label-preserving
  isomorphisms has a number of three-leaf isomorphism classes divisible by three.
* `DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsExistsCardDivFactorialEq.three_le`
  such a nonempty class has at least three isomorphism classes.

The private quotient abbreviation is
`DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsExistsCardDivFactorialEq.Classes`.

## References

* Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
  networks with few reticulation vertices: exact enumeration and corrections", Australasian
  Journal of Combinatorics 81 (2021), 257–282, <https://ajc.maths.uq.edu.au/v81.p257>;
  arXiv:2006.15784, <https://doi.org/10.48550/arXiv.2006.15784>, Appendix, Corollary.
-/

namespace DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsExistsCardDivFactorialEq

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

private abbrev Classes {m : ℕ} (C : Finset (LeafLabelled m 3)) :=
  Quot fun x y : {p : LeafLabelled m 3 // p ∈ C} => LeafLabelledIso x.val y.val

private theorem three_dvd {m : ℕ} (C : Finset (LeafLabelled m 3))
    (hC : ∀ p ∈ C, IsNetwork p.val.1 p.val.2.1)
    (hiso : ∀ p ∈ C, ∀ q : LeafLabelled m 3, LeafLabelledIso p q → q ∈ C)
    (hclosed : ∀ p ∈ C, ∀ π : Equiv.Perm (Fin 3), ∀ q : LeafLabelled m 3,
      q.val.1 = p.val.1 → q.val.2.1 = p.val.2.1 → q.val.2.2 = p.val.2.2 ∘ π → q ∈ C) :
    3 ∣ Nat.card (Classes C) := by
  obtain ⟨a, j, hj⟩ :=
    WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.exists_card_div_factorial_eq
      C hC hiso hclosed
  change (Nat.card (Classes C) : ℚ) / (Nat.factorial 3 : ℚ) = (a : ℚ) / 2 ^ j at hj
  norm_num at hj
  have hj' : (Nat.card (Classes C) : ℚ) * 2 ^ j = (a : ℚ) * 6 :=
    (div_eq_div_iff (by norm_num) (pow_ne_zero j (by norm_num))).mp hj
  have hid : Nat.card (Classes C) * 2 ^ j = a * 6 := by exact_mod_cast hj'
  have hd : 3 ∣ Nat.card (Classes C) * 2 ^ j := by
    rw [hid]
    exact dvd_mul_of_dvd_right (by decide : 3 ∣ 6) a
  rcases Nat.prime_three.dvd_mul.mp hd with h | h
  · exact h
  · have htwo := Nat.prime_three.dvd_of_dvd_pow h
    norm_num at htwo

/--
`DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsExistsCardDivFactorialEq.three_le`
A nonempty finite class of binary networks with three bijectively labelled leaves, closed under
leaf-label permutations and root- and label-preserving isomorphisms, has at least three
isomorphism classes. -/
public theorem three_le {m : ℕ} (C : Finset (LeafLabelled m 3))
    (hC : ∀ p ∈ C, IsNetwork p.val.1 p.val.2.1)
    (hiso : ∀ p ∈ C, ∀ q : LeafLabelled m 3, LeafLabelledIso p q → q ∈ C)
    (hclosed : ∀ p ∈ C, ∀ π : Equiv.Perm (Fin 3), ∀ q : LeafLabelled m 3,
      q.val.1 = p.val.1 → q.val.2.1 = p.val.2.1 → q.val.2.2 = p.val.2.2 ∘ π → q ∈ C)
    (hne : C.Nonempty) :
    3 ≤ Nat.card (Quot fun x y : {p : LeafLabelled m 3 // p ∈ C} =>
      LeafLabelledIso x.val y.val) := by
  change 3 ≤ Nat.card (Classes C)
  obtain ⟨p, hp⟩ := hne
  have : Nonempty (Classes C) := ⟨Quot.mk _ ⟨p, hp⟩⟩
  have hpos : 0 < Nat.card (Classes C) := Nat.card_pos
  obtain ⟨k, hk⟩ := three_dvd C hC hiso hclosed
  omega

end DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsExistsCardDivFactorialEq
