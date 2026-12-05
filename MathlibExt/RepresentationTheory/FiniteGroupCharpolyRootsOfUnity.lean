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
# Eigenvalues of representations of finite groups are roots of unity

An eigenvalue of a matrix `M` with `M ^ n = 1` over a field is an `n`-th root of unity
(`Matrix.pow_eq_one_of_isRoot_charpoly`). Over a domain in which `X ^ n - 1` has `n` roots counted
with multiplicity, for `n > 0`, the characteristic polynomial of such a matrix is a product of
`X - α` over `n`-th roots of unity `α`, again with multiplicity
(`Matrix.exists_charpoly_eq_prod_of_pow_eq_one`). For a representation `ρ : H → GL₂(R)` of a finite
group over a domain `R` in which `X ^ |H| - 1` has `|H|` roots counted with multiplicity,
`det (1 - ρ(h) T) = (1 - α T)(1 - β T)` with `α`, `β` roots of unity of order dividing `|H|`
(`Matrix.GeneralLinearGroup.charpolyRev_eq_prod_of_finite`), Deligne–Serre §8.6. Without that
hypothesis on `R` the factorization can fail: a rational matrix of order three can have
`det (1 - M T) = 1 + T + T²`, which does not factor over `ℚ`.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace Matrix

variable {R : Type*} [CommRing R] [IsDomain R]

-- An eigenvalue of a matrix of finite order `n` is an `n`-th root of unity.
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

-- The characteristic polynomial of a matrix of finite order `n` over a domain in which `X ^ n - 1`
-- has `n` roots is the product of `X - α` over `n`-th roots of unity `α`.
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

-- For a representation of a finite group `H` in `GL₂` of a domain in which `X ^ |H| - 1` has
-- `|H|` roots, every `ρ h` has trace `α + β` and determinant `α β` for `|H|`-th roots of unity
-- `α`, `β`: `det (1 - ρ(h) T) = (1 - α T)(1 - β T)`.
theorem GeneralLinearGroup.exists_trace_det_eq_of_finite {H : Type*} [Group H] [Fintype H]
    (ρ : H →* GL (Fin 2) R)
    (hroots : (X ^ Fintype.card H - 1 : R[X]).roots.card = Fintype.card H) (h : H) :
    ∃ α β : R, α ^ Fintype.card H = 1 ∧ β ^ Fintype.card H = 1 ∧
      (ρ h : Matrix (Fin 2) (Fin 2) R).trace = α + β ∧
      (ρ h : Matrix (Fin 2) (Fin 2) R).det = α * β := by
  have hM : (ρ h : Matrix (Fin 2) (Fin 2) R) ^ Fintype.card H = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  obtain ⟨s, hs, hchar⟩ := exists_charpoly_eq_prod_of_pow_eq_one Fintype.card_pos hM hroots
  have hcard : Multiset.card s = 2 := by
    have := congrArg natDegree hchar
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_multiset_prod_of_monic _ (fun f hf => by
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hf
        exact monic_X_sub_C a)] at this
    simpa using this.symm
  obtain ⟨α, β, rfl⟩ := Multiset.card_eq_two.mp hcard
  refine ⟨α, β, hs α (by simp), hs β (by simp), ?_, ?_⟩
  · rw [Matrix.trace_eq_neg_charpoly_coeff, hchar]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, Fintype.card_fin]
    simp [coeff_mul_X_sub_C]
    ring
  · rw [Matrix.det_eq_sign_charpoly_coeff, hchar]
    simp

/-- **Eigenvalues of a representation of a finite group are bounded roots of unity.** Let `H` be a
finite group, `R` a domain in which `X ^ |H| - 1` has `|H|` roots counted with multiplicity, and
`ρ : H → GL₂(R)` a homomorphism. Then for every `h ∈ H` there are `|H|`-th roots of unity
`α, β ∈ R`, possibly equal, with
$$\det(1 - \rho(h) T) = (1 - \alpha T)(1 - \beta T).$$
The statement does not include the uniform consequence that, for every bound `A ≥ |H|`, these
polynomials lie in a single finite family depending only on `R` and `A`; that consequence, with the
trace and the determinant, is `Matrix.exists_det_one_sub_mul_X_factor_of_finite_group` on `main`
(module `MathlibExt.RepresentationTheory.FiniteGroupRankTwoRootsOfUnity`).

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.6, p. 526, the eigenvalue step ("les valeurs propres de l'élément de Frobenius
$F_{p,\rho}$ sont des racines de l'unité d'ordre ≤ A (puisque l'image de ρ est isomorphe à $G_l$,
donc d'ordre ≤ A)"). -/
theorem GeneralLinearGroup.charpolyRev_eq_prod_of_finite {H : Type*} [Group H] [Fintype H]
    (ρ : H →* GL (Fin 2) R)
    (hroots : (X ^ Fintype.card H - 1 : R[X]).roots.card = Fintype.card H) (h : H) :
    ∃ α β : R, α ^ Fintype.card H = 1 ∧ β ^ Fintype.card H = 1 ∧
      (ρ h : Matrix (Fin 2) (Fin 2) R).charpolyRev = (1 - C α * X) * (1 - C β * X) := by
  obtain ⟨α, β, hα, hβ, htr, hdet⟩ := exists_trace_det_eq_of_finite ρ hroots h
  refine ⟨α, β, hα, hβ, ?_⟩
  rw [Matrix.charpolyRev_fin_two, htr, hdet, map_add, map_mul]
  ring

end Matrix
