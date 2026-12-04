/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Etale.FlatAtPrime

/-!
# Tests for the étaleness of a flat algebra at a prime
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.Etale.FlatAtPrime

open IsLocalRing

/-- A flat algebra of finite presentation whose fibre condition holds at `q` is étale at `q`. -/
example {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [Algebra.FinitePresentation R S] (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    [q.LiesOver p] [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
    (hsep : Algebra.IsSeparable p.ResidueField q.ResidueField)
    (hmax : Ideal.map (algebraMap R (Localization.AtPrime q)) p =
      maximalIdeal (Localization.AtPrime q)) :
    Algebra.IsEtaleAt R q :=
  (Algebra.isEtaleAt_iff_map_eq_of_flat p q).mpr ⟨hsep, hmax⟩

/-- At a prime where a flat algebra of finite presentation is étale, `p S_q` is the maximal ideal
of `S_q`. -/
example {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [Algebra.FinitePresentation R S] (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    [q.LiesOver p] [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
    [Algebra.IsEtaleAt R q] :
    Ideal.map (algebraMap R (Localization.AtPrime q)) p = maximalIdeal (Localization.AtPrime q) :=
  ((Algebra.isEtaleAt_iff_map_eq_of_flat p q).mp inferInstance).2

end MathlibExtTest.RingTheory.Etale.FlatAtPrime
