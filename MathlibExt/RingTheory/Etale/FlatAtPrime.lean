/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Étaleness of a flat algebra at a prime

* `Algebra.isEtaleAt_iff_map_eq_of_flat`: a flat algebra `S` of finite presentation over `R` is
  étale at a prime `q` over `p` if and only if the residue field extension `κ(q) / κ(p)` is
  finite separable and `p S_q` is the maximal ideal of `S_q`, that is, if and only if its fibre
  over `p` is unramified, hence étale, at `q`.

An étale algebra is unramified, and Mathlib's `Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat` gives
the converse for a flat algebra of finite presentation; `Algebra.isUnramifiedAt_iff_map_eq`
describes the unramified primes.

Reference: the Stacks project, Morphisms of Schemes, Lemma 29.37.15 (Tag 02GU), conditions (1) and
(6), for a flat morphism.
-/

@[expose] public section

open IsLocalRing

namespace Algebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **Étaleness of a flat algebra at a prime.** Let `S` be a flat `R`-algebra of finite
presentation, `q` a prime of `S` and `p` the prime of `R` under it. Then `S` is étale over `R` at
`q` if and only if the residue field extension `κ(q) / κ(p)` is finite separable and `p S_q` is the
maximal ideal of `S_q`, that is, if and only if the fibre of `S` over `p` is unramified, hence
étale, at `q`. This is the Stacks project, Morphisms of Schemes, Lemma 29.37.15 (Tag 02GU),
conditions (1) and (6), for a flat morphism. -/
theorem isEtaleAt_iff_map_eq_of_flat [Module.Flat R S] [Algebra.FinitePresentation R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)] :
    Algebra.IsEtaleAt R q ↔ Algebra.IsSeparable p.ResidueField q.ResidueField ∧
      Ideal.map (algebraMap R (Localization.AtPrime q)) p =
        maximalIdeal (Localization.AtPrime q) := by
  rw [← Algebra.isUnramifiedAt_iff_map_eq R p q]
  constructor
  · intro h
    exact inferInstanceAs (Algebra.FormallyUnramified R (Localization.AtPrime q))
  · intro h
    exact Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat q

end Algebra
