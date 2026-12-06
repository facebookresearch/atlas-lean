/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Uniqueness of rank and invariant factors over a principal ideal domain -/

@[expose] public section

namespace MathlibExt.Algebra.RankInvariantFactorsUniquenessWanted

open scoped DirectSum

/-- Uniqueness of the rank and invariant factors of a finitely generated module over a
principal ideal domain: two decompositions into a finite free module and cyclic quotients by
nonzero nonunit factors, ordered by divisibility, have equal free ranks, equal numbers of cyclic
factors, and equal principal ideals at corresponding positions. Equivalently, corresponding
factors are associated, by `Ideal.span_singleton_eq_span_singleton`. Zero ranks and empty factor
families are allowed; `Fin.cast` preserves positions when identifying the two index types.

Sources: Paul Garrett, *Abstract Algebra*, course notes 2023–24,
https://www-users.cse.umn.edu/~garrett/m/algebra/, §10.1, Theorem 1.0.1, and §28.8,
Corollary 8.0.3; Keith Conrad, *Modules over a PID*,
https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf, Lemma 1.1 and §4. -/
public theorem_wanted rank_invariantFactors_unique
    (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (r s k l : ℕ) (a : Fin k → R) (b : Fin l → R)
    (ha_nonzero : ∀ i, a i ≠ 0) (hb_nonzero : ∀ i, b i ≠ 0)
    (ha_nonunit : ∀ i, ¬ IsUnit (a i)) (hb_nonunit : ∀ i, ¬ IsUnit (b i))
    (ha_chain : ∀ i j : Fin k, i ≤ j → a i ∣ a j)
    (hb_chain : ∀ i j : Fin l, i ≤ j → b i ∣ b j)
    (ha_decomp : Nonempty (M ≃ₗ[R] (Fin r →₀ R) × ⨁ i : Fin k, R ⧸ Ideal.span {a i}))
    (hb_decomp : Nonempty (M ≃ₗ[R] (Fin s →₀ R) × ⨁ i : Fin l, R ⧸ Ideal.span {b i})) :
    r = s ∧ ∃ hkl : k = l, ∀ i : Fin k,
      Ideal.span {a i} = Ideal.span {b (Fin.cast hkl i)}

end MathlibExt.Algebra.RankInvariantFactorsUniquenessWanted
