/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_Polynomial_nonempty_linearEquiv_of_finrank_torsionBy_cyclotomic_eq.lean`
and
`P2M/Sol/S_Polynomial_nonempty_linearEquiv_of_finrank_torsionBy_cyclotomic_eq.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

universe u v

open Polynomial Module
open scoped DirectSum

noncomputable section

namespace Polynomial

/-- For a positive integer `n`, a `ℚ[X]`-module `P` annihilated by `X ^ n - 1` is the direct sum,
over the divisors `d` of `n`, of its `Φ_d`-torsion submodules, where `Φ_d` is the `d`-th cyclotomic
polynomial. -/
private def torsionByCyclotomicDecomposition (P : Type*) [AddCommGroup P] [Module ℚ[X] P]
    {n : ℕ} (hn : 0 < n) (hP : Module.IsTorsionBy ℚ[X] P ((X : ℚ[X]) ^ n - 1)) :
    P ≃ₗ[ℚ[X]] ⨁ d : n.divisors, Submodule.torsionBy ℚ[X] P (cyclotomic d ℚ) := by
  classical
  have hprod : ∏ d ∈ n.divisors, cyclotomic d ℚ = (X : ℚ[X]) ^ n - 1 :=
    prod_cyclotomic_eq_X_pow_sub_one hn ℚ
  have hcop : (n.divisors : Set ℕ).Pairwise (Function.onFun IsCoprime fun d => cyclotomic d ℚ) :=
    fun i _ j _ hij => cyclotomic.isCoprime_rat hij
  have hPt : Module.IsTorsionBy ℚ[X] P (∏ d ∈ n.divisors, cyclotomic d ℚ) := by
    rw [hprod]; exact hP
  exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun d : n.divisors =>
      Submodule.torsionBy ℚ[X] P (cyclotomic d ℚ)) (Submodule.torsionBy_isInternal hcop hPt)).symm

/-- Let `Φ ∈ ℚ[X]` be irreducible, and let `P` be a finite-dimensional `ℚ`-vector space with a
compatible `ℚ[X]`-module structure. Then the `Φ`-torsion submodule `T` of `P` is `ℚ[X]`-isomorphic
to `(ℚ[X] ⧸ (Φ)) ^ k`, where `k = finrank ℚ T / finrank ℚ (ℚ[X] ⧸ (Φ))`. -/
private theorem nonempty_linearEquiv_torsionBy_pi_of_irreducible
    {P : Type*} [AddCommGroup P] [Module ℚ[X] P] [Module ℚ P]
    [IsScalarTower ℚ ℚ[X] P] [FiniteDimensional ℚ P] {Φ : ℚ[X]} (hΦ : Irreducible Φ) :
    Nonempty (Submodule.torsionBy ℚ[X] P Φ ≃ₗ[ℚ[X]]
      (Fin (Module.finrank ℚ (Submodule.torsionBy ℚ[X] P Φ) /
        Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {Φ})) → ℚ[X] ⧸ Ideal.span {Φ})) := by
  have : Fact (Irreducible Φ) := ⟨hΦ⟩
  let : Field (ℚ[X] ⧸ Ideal.span {Φ}) := inferInstanceAs (Field (AdjoinRoot Φ))
  have : Module.Finite ℚ (ℚ[X] ⧸ Ideal.span {Φ}) := (AdjoinRoot.powerBasis hΦ.ne_zero).finite
  have : Module.Finite ℚ (Submodule.torsionBy ℚ[X] P Φ) :=
    Module.Finite.of_injective ((Submodule.torsionBy ℚ[X] P Φ).subtype.restrictScalars ℚ)
      Subtype.val_injective
  have : Module.Finite (ℚ[X] ⧸ Ideal.span {Φ}) (Submodule.torsionBy ℚ[X] P Φ) :=
    Module.Finite.of_restrictScalars_finite ℚ (ℚ[X] ⧸ Ideal.span {Φ}) _
  rw [Module.finrank_div_finrank_cancel_left_of_nontrivial]
  exact ⟨(Module.finBasis (ℚ[X] ⧸ Ideal.span {Φ})
    (Submodule.torsionBy ℚ[X] P Φ)).equivFun.restrictScalars ℚ[X]⟩

/-- **Modules over the rational polynomial ring killed by Xⁿ − 1.** Let `n > 0`, and let `M` and `N`
be finite-dimensional `ℚ`-vector spaces carrying compatible `ℚ[X]`-module structures, both
annihilated by `X ^ n - 1`. If, for every divisor `d` of `n`, the `ℚ`-dimensions of the
`Φ_d`-torsion submodules of `M` and `N` agree, where `Φ_d` is the `d`-th cyclotomic polynomial, then
`M` and `N` are isomorphic as `ℚ[X]`-modules. -/
public theorem nonempty_linearEquiv_of_finrank_torsionBy_cyclotomic_eq
    {M : Type u} [AddCommGroup M] [Module ℚ[X] M] [Module ℚ M]
    [IsScalarTower ℚ ℚ[X] M] [FiniteDimensional ℚ M]
    {N : Type v} [AddCommGroup N] [Module ℚ[X] N] [Module ℚ N]
    [IsScalarTower ℚ ℚ[X] N] [FiniteDimensional ℚ N]
    {n : ℕ} (hn : 0 < n)
    (hM : Module.IsTorsionBy ℚ[X] M ((X : ℚ[X]) ^ n - 1))
    (hN : Module.IsTorsionBy ℚ[X] N ((X : ℚ[X]) ^ n - 1))
    (h : ∀ d, d ∣ n → Module.finrank ℚ (Submodule.torsionBy ℚ[X] M (cyclotomic d ℚ)) =
      Module.finrank ℚ (Submodule.torsionBy ℚ[X] N (cyclotomic d ℚ))) :
    Nonempty (M ≃ₗ[ℚ[X]] N) := by
  let eM := torsionByCyclotomicDecomposition M hn hM
  let eN := torsionByCyclotomicDecomposition N hn hN
  have hcomp : ∀ (Φ : ℚ[X]), Irreducible Φ →
      Module.finrank ℚ (Submodule.torsionBy ℚ[X] M Φ) =
        Module.finrank ℚ (Submodule.torsionBy ℚ[X] N Φ) →
      Nonempty (Submodule.torsionBy ℚ[X] M Φ ≃ₗ[ℚ[X]] Submodule.torsionBy ℚ[X] N Φ) := by
    intro Φ hΦ hfin
    obtain ⟨fM⟩ := nonempty_linearEquiv_torsionBy_pi_of_irreducible (P := M) hΦ
    obtain ⟨fN⟩ := nonempty_linearEquiv_torsionBy_pi_of_irreducible (P := N) hΦ
    rw [hfin] at fM
    exact ⟨fM ≪≫ₗ fN.symm⟩
  let ed := fun d : n.divisors => (hcomp (cyclotomic d ℚ)
    (cyclotomic.irreducible_rat (Nat.pos_of_mem_divisors d.2))
    (h d (Nat.dvd_of_mem_divisors d.2))).some
  exact ⟨eM ≪≫ₗ (DFinsupp.mapRange.linearEquiv ed) ≪≫ₗ eN.symm⟩

end Polynomial

end
