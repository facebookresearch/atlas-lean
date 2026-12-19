/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Comaximality detected in the normalization and at primes

## References

* P. L. Clark, [*8430 Handout 6*](https://web.archive.org/web/20140323153159id_/http://math.uga.edu/~pete/8430notes6.pdf),
  Proposition 4, pp. 3–4.
-/

namespace MetaMathlibExt
open Ideal

/-- **Testing comaximality after normalization and localization, general form.**
Let $R$ be a commutative ring, let $S$ be the integral closure of $R$ in its total ring of
fractions `FractionRing R` (the localization of $R$ at its non-zero-divisors), and let $I,J$ be
ideals of $R$. Then $I+J=R$ precisely when $IS+JS=S$, and $I+J=R$ precisely when
$IR_{\mathfrak p}$ is the unit ideal for every prime ideal $\mathfrak p$ of $R$ containing $J$.

Source: P. L. Clark, *8430 Handout 6*,
Proposition 4, pp. 3–4, states the equivalence of these three conditions for nonzero ideals of a
one-dimensional Noetherian domain; this form drops those hypotheses. -/
public theorem comaximal_iff_integralClosure_and_localization (R : Type*) [CommRing R]
    (I J : Ideal R) :
    let S := integralClosure R (FractionRing R)
    (I ⊔ J = ⊤ ↔ I.map (algebraMap R S) ⊔ J.map (algebraMap R S) = ⊤) ∧
      (I ⊔ J = ⊤ ↔ ∀ (P : Ideal R) [P.IsPrime], J ≤ P →
        I.map (algebraMap R (Localization.AtPrime P)) = ⊤) := by
  let S := integralClosure R (FractionRing R)
  let f := algebraMap R S
  have hinj : Function.Injective f := fun _ _ h ↦ IsFractionRing.injective R (FractionRing R)
    (congrArg Subtype.val h)
  constructor
  · rw [← Ideal.map_sup]
    exact (Ideal.map_eq_top_iff f hinj (fun x ↦ integralClosure.isIntegral x)).symm
  · constructor
    · intro h P hp hJ
      apply IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime P) (I := I) (p := P)
      exact fun hI ↦ hp.ne_top (top_unique (h ▸ sup_le hI hJ))
    · intro h
      by_contra hn
      obtain ⟨P, hp, hs⟩ := Ideal.exists_le_maximal (I ⊔ J) hn
      let A := Localization.AtPrime P
      have he := h P (le_sup_right.trans hs)
      have H := Ideal.map_mono (f := algebraMap R A) (le_sup_left.trans hs : I ≤ P)
      rw [he, IsLocalization.AtPrime.map_eq_maximalIdeal P A] at H
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_unique H)

/-- **Testing comaximality after normalization and localization.**
Let $R$ be a one-dimensional Noetherian domain, let $S$ be its integral closure in its own
fraction field, and let $I,J$ be nonzero ideals of $R$. Then $I+J=R$ precisely when
$IS+JS=S$. Equivalently, $IR_{\mathfrak p}$ is the unit ideal for every prime ideal
$\mathfrak p$ of $R$ containing $J$.
The hypotheses (domain, Noetherian, dimension one, $I$ and $J$ nonzero) are the source's, under
which $S$ is a Dedekind domain; the proof does not need them, as it follows from
`comaximal_iff_integralClosure_and_localization`.

Source: P. L. Clark, [*8430 Handout 6*](https://web.archive.org/web/20140323153159id_/http://math.uga.edu/~pete/8430notes6.pdf),
Proposition 4, pp. 3–4, states the equivalence of these three conditions. -/
public theorem order_comaximality_normalization_localization (R : Type*) [CommRing R]
    [_hdom : IsDomain R] [_hnoeth : IsNoetherianRing R] (_hd : ringKrullDim R = 1)
    (I J : Ideal R) (_hI : I ≠ ⊥) (_hJ : J ≠ ⊥) :
    let S := integralClosure R (FractionRing R)
    (I ⊔ J = ⊤ ↔ I.map (algebraMap R S) ⊔ J.map (algebraMap R S) = ⊤) ∧
      (I ⊔ J = ⊤ ↔ ∀ (P : Ideal R) [P.IsPrime], J ≤ P →
        I.map (algebraMap R (Localization.AtPrime P)) = ⊤) :=
  comaximal_iff_integralClosure_and_localization R I J

end MetaMathlibExt
