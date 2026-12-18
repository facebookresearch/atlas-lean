/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DirichletSUnitTheorem

/-!
# Tests for Dirichlet's `S`-unit theorem

Taking only infinite places recovers the ordinary unit rank. Adjoining one prime raises that
rank by one, without any principality assumption on the prime.
-/

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

private theorem rank_with_finite_places (T : Finset (FinitePlace K)) :
    Module.finrank ℤ (Additive ({v : HeightOneSpectrum (𝓞 K) | FinitePlace.mk v ∈ T}.unit K)) =
      Fintype.card (InfinitePlace K) + T.card - 1 := by
  let S : Finset (Place K) := Finset.univ.disjSum T
  have hS (w : InfinitePlace K) : Place.infinitePlace w ∈ S :=
    Finset.inl_mem_disjSum.mpr (Finset.mem_univ w)
  have h := (dirichlet_sUnit_theorem S hS).2.2.1
  have hfin : {v : HeightOneSpectrum (𝓞 K) | Place.finitePlace (FinitePlace.mk v) ∈ S} =
      {v : HeightOneSpectrum (𝓞 K) | FinitePlace.mk v ∈ T} := Set.ext fun _ ↦ Finset.inr_mem_disjSum
  have hc : S.card = Fintype.card (InfinitePlace K) + T.card :=
    (Finset.card_disjSum _ T).trans (congrArg (· + T.card) Finset.card_univ)
  rwa [hfin, hc] at h

example : Module.finrank ℤ (Additive ((∅ : Set (HeightOneSpectrum (𝓞 K))).unit K)) =
    Fintype.card (InfinitePlace K) - 1 := by
  have he : {v : HeightOneSpectrum (𝓞 K) | FinitePlace.mk v ∈ (∅ : Finset _)} = ∅ := by
    ext v
    exact iff_of_false (Finset.notMem_empty _) (Set.notMem_empty _)
  have h := rank_with_finite_places (K := K) ∅
  rw [he] at h
  simpa using h

example (p : HeightOneSpectrum (𝓞 K)) :
    Module.finrank ℤ (Additive (({p} : Set (HeightOneSpectrum (𝓞 K))).unit K)) =
      Fintype.card (InfinitePlace K) := by
  have hp : {v : HeightOneSpectrum (𝓞 K) | FinitePlace.mk v ∈ ({FinitePlace.mk p} : Finset _)} =
      {p} := by
    ext v
    exact Finset.mem_singleton.trans FinitePlace.mk_eq_iff
  have h := rank_with_finite_places {FinitePlace.mk p}
  rw [hp] at h
  simpa using h
