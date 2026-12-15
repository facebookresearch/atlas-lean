/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.CharpolyFibers
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Eigenvalues of matrices of finite order are roots of unity

An eigenvalue of a matrix `M` with `M ^ n = 1` over a field is an `n`-th root of unity
(`Matrix.pow_eq_one_of_isRoot_charpoly`). Over a domain in which `X ^ n - 1` has `n` roots counted
with multiplicity, for `n > 0`, the characteristic polynomial of such a matrix is a product of
`X - α` over `n`-th roots of unity `α`, again with multiplicity
(`Matrix.exists_charpoly_eq_prod_of_pow_eq_one`), Deligne–Serre §8.6. Without that hypothesis on
the domain the factorization can fail: a rational matrix of order three can have characteristic
polynomial `X² + X + 1`, which does not factor over `ℚ`.

For a rank-two representation of a finite group, the factorization of `det (1 - ρ(h) T)`, its trace
and determinant, and its membership in a finite family are
`Matrix.exists_det_one_sub_mul_X_factor_of_finite_group` on `main`
(module `MathlibExt.RepresentationTheory.FiniteGroupRankTwoRootsOfUnity`).
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace Matrix

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **An eigenvalue of a matrix of finite order is a root of unity.** Let `F` be a field and `M` a
square matrix over `F` with `M ^ n = 1`. Then every root `μ ∈ F` of its characteristic polynomial
satisfies `μ ^ n = 1`; `n` need not be the exact order of `M`.

Deligne and Serre use this step in §8.6, at a prime `p ∤ Nℓ`, for the Frobenius element
`F_{p,ρ}` of the lift `ρ`, whose image is isomorphic to `G_ℓ` and so has order at most `A`: its
eigenvalues are roots of unity of order at most `A`. Here the field, the matrix size and the
exponent are arbitrary.

Source: [P. Deligne and J.-P. Serre, *Formes modulaires de poids 1* (§8.6,
p. 526)][deligne1974formes], where for $p \nmid N\ell$ the eigenvalues of the Frobenius element of
$\rho$ at $p$ are roots of unity of order at most $A$, since the image of $\rho$ is isomorphic to
$G_\ell$ and so has order at most $A$. -/
theorem pow_eq_one_of_isRoot_charpoly {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι F} {n : ℕ} (hM : M ^ n = 1) {μ : F}
    (hμ : M.charpoly.IsRoot μ) : μ ^ n = 1 := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hμ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  have hMv : M *ᵥ v = μ • v := by
    have h : (Matrix.scalar ι μ) *ᵥ v = μ • v := by
      ext i
      simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [Matrix.sub_mulVec, sub_eq_zero, h] at hv
    exact hv.symm
  have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul, ih, smul_smul]
      congr 1
      ring
  have := hpow n
  rw [hM, Matrix.one_mulVec] at this
  by_contra hne
  apply hv0
  have h1 : (μ ^ n - 1) • v = 0 := by rw [sub_smul, ← this, one_smul, sub_self]
  exact (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)

/-- **The characteristic polynomial of a matrix of finite order splits over roots of unity.** Let
`R` be a domain, `n > 0`, and suppose that `X ^ n - 1` has `n` roots in `R`, counted with
multiplicity. If `M ^ n = 1`, then `charpoly M = ∏ (X - α)` over a multiset of `n`-th roots of
unity `α ∈ R`, with multiplicity.

Source: [P. Deligne and J.-P. Serre, *Formes modulaires de poids 1* (§8.6,
p. 526)][deligne1974formes], the eigenvalue step: for $p \nmid N\ell$ the eigenvalues of the
Frobenius element of $\rho$ at $p$ are roots of unity of order at most $A$, as the image of $\rho$
is isomorphic to $G_\ell$ and so has order at most $A$. -/
theorem exists_charpoly_eq_prod_of_pow_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m R} {n : ℕ} (hn : 0 < n) (hM : M ^ n = 1)
    (hroots : (X ^ n - 1 : R[X]).roots.card = n) :
    ∃ s : Multiset R, (∀ α ∈ s, α ^ n = 1) ∧ M.charpoly = (s.map fun α => X - C α).prod := by
  classical
  let F := AlgebraicClosure (FractionRing R)
  let ι : R →+* F := (algebraMap (FractionRing R) F).comp (algebraMap R (FractionRing R))
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing R) F).injective.comp (IsFractionRing.injective R _)
  set p := M.charpoly with hp
  have hpm : p.Monic := Matrix.charpoly_monic M
  have hp0 : p ≠ 0 := hpm.ne_zero
  have hpF : p.map ι = (M.map ι).charpoly := (Matrix.charpoly_map M ι).symm
  have hMF : (M.map ι) ^ n = 1 := by
    rw [← Matrix.map_pow, hM, Matrix.map_one _ ι.map_zero ι.map_one]
  have hXn : (X ^ n - 1 : R[X]).natDegree = n := by
    rw [← C_1, natDegree_X_pow_sub_C]
  have hXF0 : ((X ^ n - 1 : R[X]).map ι) ≠ 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one, ← C_1]
    exact X_pow_sub_C_ne_zero hn 1
  have hrootsF : ((X ^ n - 1 : R[X]).map ι).roots = (X ^ n - 1 : R[X]).roots.map ι :=
    (roots_map_of_injective_of_card_eq_natDegree hι (hroots.trans hXn.symm)).symm
  -- every root of the characteristic polynomial over `F` comes from `R`
  have hrange : ∀ μ ∈ (p.map ι).roots, ∃ a, a ^ n = 1 ∧ ι a = μ := by
    intro μ hμ
    have hroot : (M.map ι).charpoly.IsRoot μ := by
      rw [← hpF]
      exact (mem_roots (hpm.map ι).ne_zero).mp hμ
    have hμn := pow_eq_one_of_isRoot_charpoly hMF hroot
    have hmem : μ ∈ ((X ^ n - 1 : R[X]).map ι).roots := by
      rw [mem_roots hXF0]
      simp [hμn]
    rw [hrootsF, Multiset.mem_map] at hmem
    obtain ⟨a, ha, rfl⟩ := hmem
    refine ⟨a, ?_, rfl⟩
    have := (mem_roots (by rw [← C_1]; exact X_pow_sub_C_ne_zero hn 1)).mp ha
    simpa [sub_eq_zero] using this
  -- the roots of `p` over `F` are the images of its roots over `R`
  have heq : (p.map ι).roots = p.roots.map ι := by
    ext b
    by_cases hb : ∃ a, ι a = b
    · obtain ⟨a, rfl⟩ := hb
      rw [Multiset.count_map_eq_count' _ _ hι, count_roots, count_roots,
        ← eq_rootMultiplicity_map hι]
    · have h1 : b ∉ (p.map ι).roots := fun h => by
        obtain ⟨a, -, ha⟩ := hrange b h
        exact hb ⟨a, ha⟩
      have h2 : b ∉ p.roots.map ι := fun h => by
        obtain ⟨a, -, ha⟩ := Multiset.mem_map.mp h
        exact hb ⟨a, ha⟩
      rw [Multiset.count_eq_zero_of_notMem h1, Multiset.count_eq_zero_of_notMem h2]
  have hcard : p.roots.card = p.natDegree := by
    have h1 : (p.map ι).roots.card = (p.map ι).natDegree := IsAlgClosed.card_roots_eq_natDegree
    rw [heq, Multiset.card_map, hpm.natDegree_map] at h1
    exact h1
  refine ⟨p.roots, fun α hα => ?_, (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpm hcard).symm⟩
  have hαF : ι α ∈ (p.map ι).roots := by
    rw [heq]
    exact Multiset.mem_map_of_mem _ hα
  obtain ⟨a, ha, hια⟩ := hrange _ hαF
  rw [← hι hια]
  exact ha

end Matrix
