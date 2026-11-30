/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic

/-!
# Adjoining an `n`-th root is faithfully flat

For a commutative ring `R`, adjoining a root of a monic polynomial of positive degree gives a
faithfully flat `R`-algebra (`Polynomial.Monic.faithfullyFlat_adjoinRoot`), as it is free of
positive rank. In particular, for `n ≠ 0` and `u ∈ R`, `Spec R[X]/(Xⁿ - u) → Spec R` is surjective
(`AdjoinRoot.comap_surjective_X_pow_sub_C`). The root is an `n`-th root of `u`, and a unit when `u`
is (`AdjoinRoot.isUnit_root_X_pow_sub_C`). With `AdjoinRoot.etale_and_finite_X_pow_sub_C_of_isUnit`,
for `n` and `u` invertible this is an étale covering on which `u` becomes an `n`-th power.

## Main results

* `AdjoinRoot.comap_surjective_X_pow_sub_C`.
-/

@[expose] public section

open Polynomial

variable {R : Type*} [CommRing R]

-- Adjoining a root of a monic polynomial of positive degree over a nontrivial ring gives a free
-- algebra of positive rank, hence a faithfully flat one.
theorem Polynomial.Monic.faithfullyFlat_adjoinRoot [Nontrivial R] {f : R[X]} (hf : f.Monic)
    (hd : f.natDegree ≠ 0) : Module.FaithfullyFlat R (AdjoinRoot f) := by
  have : Module.Free R (AdjoinRoot f) := hf.free_adjoinRoot
  have hdim : 0 < (AdjoinRoot.powerBasis' hf).dim := by
    rw [AdjoinRoot.powerBasis'_dim]
    omega
  have : Nontrivial (AdjoinRoot f) :=
    nontrivial_of_ne _ 0 ((AdjoinRoot.powerBasis' hf).basis.ne_zero ⟨0, hdim⟩)
  infer_instance

namespace AdjoinRoot

/-- **Adjoining an `n`-th root is surjective on spectra.** For a commutative ring `R`, an integer
`n ≠ 0` and `u ∈ R`, the map `Spec R[X]/(Xⁿ - u) → Spec R` is surjective: the algebra is free of
rank `n` over `R`, hence faithfully flat. -/
theorem comap_surjective_X_pow_sub_C (u : R) {n : ℕ} (hn0 : n ≠ 0) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R (AdjoinRoot (X ^ n - C u : R[X])))) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro p
    exact (p.isPrime.ne_top (Subsingleton.elim _ _)).elim
  have := (monic_X_pow_sub_C u hn0).faithfullyFlat_adjoinRoot
    (by rw [natDegree_X_pow_sub_C]; exact hn0)
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat

-- The adjoined root of `Xⁿ - u` is an `n`-th root of `u`.
theorem root_pow_eq_of_X_pow_sub_C (u : R) (n : ℕ) :
    root (X ^ n - C u : R[X]) ^ n = of (X ^ n - C u) u := by
  have h0 : mk (X ^ n - C u : R[X]) (X ^ n - C u) = 0 := mk_self
  rwa [map_sub, map_pow, mk_X, mk_C, sub_eq_zero] at h0

-- The adjoined root of `Xⁿ - u` is a unit when `u` is a unit and `n ≠ 0`.
theorem isUnit_root_X_pow_sub_C {u : R} (hu : IsUnit u) {n : ℕ} (hn0 : n ≠ 0) :
    IsUnit (root (X ^ n - C u : R[X])) := by
  refine (isUnit_pow_iff hn0).mp ?_
  rw [root_pow_eq_of_X_pow_sub_C]
  exact hu.map _

end AdjoinRoot
