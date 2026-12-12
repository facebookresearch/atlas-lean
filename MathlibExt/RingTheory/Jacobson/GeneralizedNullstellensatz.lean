/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Jacobson.Ring

/-!
# The generalized Hilbert Nullstellensatz for Jacobson rings

For a Jacobson ring `R` and a finitely generated `R`-algebra `R'`, the contraction to `R` of a
maximal ideal of `R'` is maximal, the residue field of `R'` is algebraic over the residue field of
`R` embedded in it, and `R'` is again a Jacobson ring. The statement uses the source's definition
of a Jacobson ring: the radical of every ideal is the intersection of the maximal ideals containing
it, `Ideal.jacobson`.

The proof combines Mathlib's `isJacobsonRing_of_finiteType` and
`finite_of_finite_type_of_isJacobsonRing` with the maximality of contractions along integral
maps.
-/

@[expose] public section

namespace Ideal

/-- **Generalized Hilbert Nullstellensatz for Jacobson rings.** All rings are commutative with $1$.
Let $R$ be a Jacobson ring, that is, for every ideal $\mathfrak a$ of $R$ the radical
$\sqrt{\mathfrak a}$ equals the intersection of all maximal ideals of $R$ containing
$\mathfrak a$ (for $\mathfrak a = R$ this intersection is empty and is read as $R$). Let $R'$ be a
finitely generated $R$-algebra with structure map $\varphi \colon R \to R'$, let $\mathfrak m'$ be
a maximal ideal of $R'$ and let $\mathfrak m = \varphi^{-1}(\mathfrak m')$ be its contraction to
$R$. Then:

1. $\mathfrak m$ is a maximal ideal of $R$, and the field $R'/\mathfrak m'$ is algebraic over its
   subfield $R/\mathfrak m$, embedded through the map induced by $\varphi$;
2. $R'$ is a Jacobson ring.

Source: Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of
September 1, 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Theorem (15.26) (Generalized
Hilbert Nullstellensatz), p. 94. -/
theorem generalized_hilbert_nullstellensatz {R R' : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] [Algebra.FiniteType R R']
    (hR : ∀ 𝔞 : Ideal R, 𝔞.radical = 𝔞.jacobson) (𝔪' : Ideal R') [𝔪'.IsMaximal] :
    (𝔪'.comap (algebraMap R R')).IsMaximal ∧
      Function.Injective (algebraMap (R ⧸ 𝔪'.comap (algebraMap R R')) (R' ⧸ 𝔪')) ∧
      Algebra.IsAlgebraic (R ⧸ 𝔪'.comap (algebraMap R R')) (R' ⧸ 𝔪') ∧
      ∀ 𝔞 : Ideal R', 𝔞.radical = 𝔞.jacobson := by
  have : IsJacobsonRing R := isJacobsonRing_iff.2 fun I hI => (hR I).symm.trans hI.radical
  have : IsJacobsonRing R' := isJacobsonRing_of_finiteType (A := R)
  let : Field (R' ⧸ 𝔪') := Quotient.field 𝔪'
  have : Algebra.FiniteType R (R' ⧸ 𝔪') :=
    Algebra.FiniteType.of_surjective (Quotient.mkₐ R 𝔪') (Quotient.mkₐ_surjective R 𝔪')
  have : Module.Finite R (R' ⧸ 𝔪') := finite_of_finite_type_of_isJacobsonRing R (R' ⧸ 𝔪')
  have : (⊥ : Ideal (R' ⧸ 𝔪')).IsMaximal := bot_isMaximal
  have hmax : (𝔪'.comap (algebraMap R R')).IsMaximal := by
    have h := isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R (R' ⧸ 𝔪'))
      (Algebra.isIntegral_def.mp inferInstance) (⊥ : Ideal (R' ⧸ 𝔪'))
    rwa [IsScalarTower.algebraMap_eq R R' (R' ⧸ 𝔪'), ← comap_comap, Quotient.algebraMap_eq,
      ← RingHom.ker_eq_comap_bot, mk_ker] at h
  have : Nontrivial (R ⧸ 𝔪'.comap (algebraMap R R')) := Quotient.nontrivial_iff.mpr hmax.ne_top
  have : IsScalarTower R (R ⧸ 𝔪'.comap (algebraMap R R')) (R' ⧸ 𝔪') :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (R ⧸ 𝔪'.comap (algebraMap R R')) (R' ⧸ 𝔪') :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral (R := R) x).tower_top⟩
  exact ⟨hmax, algebraMap_quotient_injective, inferInstance, fun 𝔞 => radical_eq_jacobson 𝔞⟩

end Ideal
