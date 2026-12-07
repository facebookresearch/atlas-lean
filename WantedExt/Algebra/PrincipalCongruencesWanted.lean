/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.ModelTheory.AlgebraCongruence

@[expose] public section

namespace MathlibExt.Algebra.PrincipalCongruencesWanted

open FirstOrder FirstOrder.Language

universe u v w

/-- The intersection of all algebra congruences containing the pair `(a, b)`.
Source: Moore, *The undecidability of the definability of principal subcongruences*
(2015), Section 1, https://doi.org/10.1017/jsl.2014.51. -/
def principalCongruence (L : Language.{u, v}) {A : Type w} [L.Structure A]
    [L.IsFiniteTypeAlgebra A] (a b x y : A) : Prop :=
  ∀ r : A → A → Prop, IsAlgebraCongruence L A r → r a b → r x y

/-- **Principal congruence.** For an algebra `A` of finite type and arbitrary `a, b : A`,
`principalCongruence L a b` is a congruence containing `(a, b)` and is contained in every
congruence containing that pair. Membership is membership in every such congruence.

Sources: Matthew Moore, *The undecidability of the definability of principal subcongruences*,
J. Symbolic Logic 80 (2015), 384–432, Section 1, https://doi.org/10.1017/jsl.2014.51;
Anvar M. Nurakunov and Michał M. Stronkowski, *Profiniteness in finitely generated varieties
is undecidable*, J. Symbolic Logic 83 (2018), 1566–1578, Section 2,
https://doi.org/10.1017/jsl.2017.89. -/
public theorem_wanted principalCongruence_spec (L : Language.{u, v}) (A : Type w)
    [L.Structure A] [L.IsFiniteTypeAlgebra A] (a b : A) :
    IsAlgebraCongruence L A (principalCongruence L a b) ∧
    principalCongruence L a b a b ∧
    (∀ r : A → A → Prop, IsAlgebraCongruence L A r → r a b →
      ∀ x y : A, principalCongruence L a b x y → r x y) ∧
    (∀ x y : A, principalCongruence L a b x y ↔
      ∀ r : A → A → Prop, IsAlgebraCongruence L A r → r a b → r x y)

end MathlibExt.Algebra.PrincipalCongruencesWanted
