/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Unipotent powers of endomorphisms with small orbit relations

Let `T` be an injective endomorphism of a finitely generated abelian group `A` such that, for
every `a > 0`, every element of `A` is annihilated by `p (T ^ a)` for some nonzero integer
polynomial `p` with coefficients in `{-1, 0, 1}`. We show that some positive power of `T` is
unipotent. This is the linear-algebra step in the proof that a (virtually nilpotent)-by-cyclic
group of polynomial growth is virtually nilpotent: polynomial growth provides the relations, and
the conclusion is J. Wolf's statement that a power of the generator of the cyclic factor acts
unipotently.

The proof: a polynomial with coefficients in `{-1, 0, 1}` has no complex root of absolute value
at least `2`, so every complex eigenvalue `λ` of `T` on the torsion-free quotient satisfies
`|λ| ^ a < 2` for all `a > 0`, hence `|λ| ≤ 1`. By Kronecker's theorem the eigenvalues are roots
of unity, so by the Cayley–Hamilton theorem a power of `T` is unipotent on the torsion-free
quotient. On the finite torsion subgroup `T` is a permutation, so a power of `T` is the identity
there.

## Main results

* `MathlibExt.GroupTheory.PolynomialGrowth.norm_lt_two_of_aeval_eq_zero_of_abs_coeff_le_one`:
  roots of nonzero polynomials with coefficients in `{-1, 0, 1}` have absolute value `< 2`.
* `MathlibExt.GroupTheory.PolynomialGrowth.exists_dvd_X_pow_sub_one_pow`: Kronecker's theorem
  for a monic integer polynomial whose complex roots are nonzero and lie in the closed unit disk.
* `MathlibExt.GroupTheory.PolynomialGrowth.exists_pow_sub_one_pow_eq_zero`: the unipotent power.

## References

* L. Kronecker, *Zwei Sätze über Gleichungen mit ganzzahligen Coefficienten*, J. Reine Angew.
  Math. 53 (1857), 173–175.
* J. A. Wolf, *Growth of finitely generated solvable groups and curvature of Riemannian
  manifolds*, J. Differential Geom. 2 (1968), 421–446.
* T. Tao, "A proof of Gromov's theorem", What's new (blog), 2010.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth

open Polynomial

private lemma sum_range_pow_le {t : ℝ} (ht : 2 ≤ t) (d : ℕ) :
    ∑ j ∈ Finset.range d, t ^ j ≤ t ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 0 ≤ t ^ d := by positivity
    nlinarith

/-- A nonzero integer polynomial all of whose coefficients lie in `{-1, 0, 1}` has no complex
root of absolute value at least `2`. -/
theorem norm_lt_two_of_aeval_eq_zero_of_abs_coeff_le_one {p : ℤ[X]} (hp : p ≠ 0)
    (hc : ∀ j, |p.coeff j| ≤ 1) {z : ℂ} (hz : aeval z p = 0) : ‖z‖ < 2 := by
  by_contra hlt
  push Not at hlt
  set d := p.natDegree
  have hlead : |p.coeff d| = 1 := by
    have h1 := hc d
    have h0 : p.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hp
    have : 0 < |p.coeff d| := abs_pos.mpr h0
    omega
  rw [aeval_eq_sum_range, Finset.sum_range_succ] at hz
  have key : ‖(p.coeff d : ℂ) * z ^ d‖ ≤ ∑ j ∈ Finset.range d, ‖z‖ ^ j := by
    have : (p.coeff d : ℂ) * z ^ d = -∑ j ∈ Finset.range d, (p.coeff j : ℂ) * z ^ j := by
      simp only [zsmul_eq_mul] at hz
      linear_combination hz
    rw [this, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow]
    have : ‖(p.coeff j : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast hc j
    exact mul_le_of_le_one_left (by positivity) this
  rw [norm_mul, norm_pow, Complex.norm_intCast] at key
  have h1 : ((|p.coeff d| : ℤ) : ℝ) = 1 := by exact_mod_cast hlead
  rw [Int.cast_abs] at h1
  rw [h1, one_mul] at key
  linarith [sum_range_pow_le hlt d]

private lemma pow_eq_one_of_aeval_eq_zero {χ : ℤ[X]} (hχ : χ.Monic)
    (h1 : ∀ z : ℂ, aeval z χ = 0 → ‖z‖ ≤ 1) {z : ℂ} (hz0 : z ≠ 0) (hz : aeval z χ = 0) :
    ∃ n, 0 < n ∧ z ^ n = 1 := by
  have hzi : IsIntegral ℤ z := ⟨χ, hχ, by rwa [← aeval_def]⟩
  have hzq : IsIntegral ℚ z := hzi.tower_top
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hzq
  have : NumberField K := ⟨⟩
  let x : K := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
  have hxz : algebraMap K ℂ x = z := rfl
  have hx : aeval x χ = 0 := by
    apply (algebraMap K ℂ).injective
    rw [← aeval_algebraMap_apply, hxz, hz, map_zero]
  have hx0 : x ≠ 0 := by
    intro h
    apply hz0
    rw [← hxz, h, map_zero]
  have hxi : IsIntegral ℤ x := ⟨χ, hχ, by rwa [← aeval_def]⟩
  obtain ⟨n, hn, hxn⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hx0 hxi
    fun φ => h1 _ (by
      change aeval (φ.toIntAlgHom x) χ = 0
      rw [aeval_algHom_apply, hx, map_zero])
  refine ⟨n, hn, ?_⟩
  rw [← hxz, ← map_pow, hxn, map_one]

/-- A form of Kronecker's theorem: if every complex root of a monic integer polynomial `χ` is
nonzero and has absolute value at most `1`, then all these roots are roots of unity, so `χ`
divides `(X ^ b - 1) ^ natDegree χ` for some `b > 0`. -/
theorem exists_dvd_X_pow_sub_one_pow {χ : ℤ[X]} (hχ : χ.Monic)
    (h0 : ∀ z : ℂ, aeval z χ = 0 → z ≠ 0) (h1 : ∀ z : ℂ, aeval z χ = 0 → ‖z‖ ≤ 1) :
    ∃ b, 0 < b ∧ χ ∣ (X ^ b - 1) ^ χ.natDegree := by
  have hn : ∀ z : ℂ, ∃ n, 0 < n ∧ (aeval z χ = 0 → z ^ n = 1) := by
    intro z
    by_cases hz : aeval z χ = 0
    · obtain ⟨n, hn, h⟩ := pow_eq_one_of_aeval_eq_zero hχ h1 (h0 z hz) hz
      exact ⟨n, hn, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hz⟩
  choose n hnpos hn using hn
  set f := Int.castRingHom ℂ
  set P := χ.map f
  have hPm : P.Monic := hχ.map f
  have hroot : ∀ z ∈ P.roots, aeval z χ = 0 := by
    intro z hz
    rw [mem_roots hPm.ne_zero, IsRoot, ← eval₂_eq_eval_map] at hz
    rwa [aeval_def, algebraMap_int_eq]
  have hcard : P.roots.card = χ.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective Int.cast_injective]
  set b := (P.roots.map n).prod
  refine ⟨b, Multiset.prod_pos fun k hk => ?_, ?_⟩
  · obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hk
    exact hnpos z
  rw [← map_dvd_map f Int.cast_injective hχ]
  calc P = (P.roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm
          IsAlgClosed.card_roots_eq_natDegree).symm
    _ ∣ (P.roots.map fun _ => (X ^ b - 1 : ℂ[X])).prod := by
        refine Multiset.prod_dvd_prod_of_dvd _ _ fun z hz => ?_
        rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
        obtain ⟨c, hc⟩ : n z ∣ b := Multiset.dvd_prod (Multiset.mem_map_of_mem n hz)
        rw [hc, pow_mul, hn z (hroot z hz), one_pow]
    _ = ((X ^ b - 1 : ℤ[X]) ^ χ.natDegree).map f := by
        rw [Multiset.map_const', Multiset.prod_replicate, hcard]
        simp

private lemma norm_le_one_of_forall_pow_lt_two {z : ℂ} (h : ∀ a : ℕ, 0 < a → ‖z‖ ^ a < 2) :
    ‖z‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, ha0⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hlt).eventually_ge_atTop 2).and
    (Filter.eventually_gt_atTop 0) |>.exists
  exact absurd (h a ha0) (not_lt.mpr ha)

private lemma norm_le_one_of_aeval_charpoly {F : Type*} [AddCommGroup F] [Module.Free ℤ F]
    [Module.Finite ℤ F] (S : Module.End ℤ F)
    (hS : ∀ a : ℕ, 0 < a → ∃ q : ℤ[X], (∀ μ : ℂ, aeval μ q = 0 → ‖μ‖ < 2) ∧
      aeval (S ^ a) q = 0)
    {z : ℂ} (hz : aeval z S.charpoly = 0) : ‖z‖ ≤ 1 := by
  classical
  let b := Module.Free.chooseBasis ℤ F
  let g := (Int.castRingHom ℂ).mapMatrix (m := Module.Free.ChooseBasisIndex ℤ F)
  have hM : LinearMap.toMatrixAlgEquiv b S = LinearMap.toMatrix b b S := Matrix.ext fun i j => by
    rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  obtain ⟨Mc, hMc⟩ : ∃ Mc, g (LinearMap.toMatrixAlgEquiv b S) = Mc := ⟨_, rfl⟩
  have hspec : z ∈ spectrum ℂ Mc := by
    rw [← hMc, Matrix.mem_spectrum_iff_isRoot_charpoly, RingHom.mapMatrix_apply,
      Matrix.charpoly_map, hM, LinearMap.charpoly_toMatrix, IsRoot, ← eval₂_eq_eval_map,
      ← algebraMap_int_eq, ← aeval_def]
    exact hz
  refine norm_le_one_of_forall_pow_lt_two fun a ha => ?_
  obtain ⟨q, hq, hqa⟩ := hS a ha
  have h1 : aeval (Mc ^ a) q = 0 := by
    have hMa : aeval (LinearMap.toMatrixAlgEquiv b S ^ a) q = 0 := by
      rw [← map_pow, ← AlgEquiv.coe_toAlgHom, aeval_algHom_apply, AlgEquiv.coe_toAlgHom, hqa,
        map_zero]
    rw [← hMc]
    change aeval (g.toIntAlgHom (LinearMap.toMatrixAlgEquiv b S) ^ a) q = 0
    rw [← map_pow, aeval_algHom_apply, hMa, map_zero]
  set p : ℂ[X] := (q.map (algebraMap ℤ ℂ)).comp (X ^ a)
  have h2 : aeval Mc p = 0 := by
    rw [aeval_comp, map_pow, aeval_X, aeval_map_algebraMap]
    exact h1
  have h3 := spectrum.subset_polynomial_aeval Mc p ⟨z, hspec, rfl⟩
  rw [h2] at h3
  have h4 : eval z p = 0 := by
    rcases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex ℤ F) with hι | hι
    · exact absurd hspec (by
        rw [spectrum.mem_iff, not_not]
        exact isUnit_of_subsingleton _)
    · rwa [spectrum.zero_eq, Set.mem_singleton_iff] at h3
  rw [eval_comp, eval_pow, eval_X, eval_map, ← aeval_def] at h4
  simpa [norm_pow] using hq _ h4

private lemma aeval_comp_eq {A F : Type*} [AddCommGroup A] [AddCommGroup F] (π : A →ₗ[ℤ] F)
    (T : Module.End ℤ A) (S : Module.End ℤ F) (h : S ∘ₗ π = π ∘ₗ T) (p : ℤ[X]) :
    aeval S p ∘ₗ π = π ∘ₗ aeval T p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_comp, LinearMap.comp_smul, Module.End.commute_pow_left_of_commute h n]

private lemma exists_pow_sub_one_pow_eq_zero_of_free {F : Type*} [AddCommGroup F]
    [Module.Free ℤ F] [Module.Finite ℤ F] (S : Module.End ℤ F) (hinj : Function.Injective S)
    (hS : ∀ a : ℕ, 0 < a → ∃ q : ℤ[X], (∀ μ : ℂ, aeval μ q = 0 → ‖μ‖ < 2) ∧
      aeval (S ^ a) q = 0) :
    ∃ b : ℕ, 0 < b ∧ ∃ m : ℕ, aeval S ((X ^ b - 1 : ℤ[X]) ^ m) = 0 := by
  set χ := S.charpoly
  have hmon : χ.Monic := LinearMap.charpoly_monic S
  obtain ⟨χ', hχ, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd χ hmon.ne_zero 0
  rw [C_0, sub_zero] at hχ hndvd
  set k := rootMultiplicity 0 χ
  have hmon' : χ'.Monic := (monic_X_pow k).of_mul_monic_left (hχ ▸ hmon)
  have hk : Function.Injective (S ^ k) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact hinj.iterate k
  have hS' : aeval S χ' = 0 := by
    have h := LinearMap.aeval_self_charpoly S
    rw [← show χ = S.charpoly from rfl, hχ, map_mul, map_pow, aeval_X] at h
    refine LinearMap.ext fun x => hk ?_
    rw [← mul_apply_eq_comp, h, LinearMap.zero_apply, map_zero]
  have hroot : ∀ z : ℂ, aeval z χ' = 0 → aeval z χ = 0 := fun z hz => by
    rw [hχ, map_mul, hz, mul_zero]
  have h0 : ∀ z : ℂ, aeval z χ' = 0 → z ≠ 0 := by
    rintro z hz rfl
    apply hndvd
    rw [X_dvd_iff]
    rwa [aeval_def, eval₂_at_zero, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at hz
  obtain ⟨b, hb, hdvd⟩ := exists_dvd_X_pow_sub_one_pow hmon' h0
    fun z hz => norm_le_one_of_aeval_charpoly S hS (hroot z hz)
  exact ⟨b, hb, _, aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hS'⟩

private lemma exists_aeval_pow_eq_zero {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (T : Module.End ℤ A)
    (h : ∀ a : ℕ, 0 < a → ∀ v : A, ∃ p : Polynomial ℤ, p ≠ 0 ∧ (∀ j, |p.coeff j| ≤ 1) ∧
      Polynomial.aeval (T ^ a) p v = 0) (a : ℕ) (ha : 0 < a) :
    ∃ q : ℤ[X], (∀ μ : ℂ, aeval μ q = 0 → ‖μ‖ < 2) ∧ aeval (T ^ a) q = 0 := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := A)
  choose p hp0 hpc hpv using h a ha
  refine ⟨∏ v ∈ s, p v, fun μ hμ => ?_, ?_⟩
  · rw [map_prod, Finset.prod_eq_zero_iff] at hμ
    obtain ⟨v, -, hv⟩ := hμ
    exact norm_lt_two_of_aeval_eq_zero_of_abs_coeff_le_one (hp0 v) (hpc v) hv
  · refine LinearMap.ext_on hs fun v hv => ?_
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem p hv
    rw [hc, mul_comm, map_mul, mul_apply_eq_comp, hpv, map_zero, LinearMap.zero_apply]

private lemma exists_pow_eq_self_on_torsion {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (T : Module.End ℤ A) (hT : Function.Injective T)
    (hmaps : ∀ x ∈ Submodule.torsion ℤ A, T x ∈ Submodule.torsion ℤ A) :
    ∃ e : ℕ, 0 < e ∧ ∀ y ∈ Submodule.torsion ℤ A, (T ^ e) y = y := by
  set t := Submodule.torsion ℤ A
  have : Finite t := Module.finite_of_fg_torsion t (Submodule.torsion_isTorsion)
  let R := T.restrict hmaps
  have hR : Function.Injective R := fun x y hxy => Subtype.ext (hT (congrArg Subtype.val hxy))
  have : Finite (Module.End ℤ t) := Finite.of_injective _ LinearMap.coe_injective
  have key : ∀ i j : ℕ, i < j → R ^ i = R ^ j →
      ∃ e : ℕ, 0 < e ∧ ∀ y ∈ t, (T ^ e) y = y := by
    intro i j hlt heq
    refine ⟨j - i, by omega, fun y hy => ?_⟩
    have hRi : Function.Injective (R ^ i) := by
      rw [FunLike.coe_pow_eq_iterate]
      exact hR.iterate i
    have h1 : (R ^ i) ((R ^ (j - i)) ⟨y, hy⟩) = (R ^ i) ⟨y, hy⟩ := by
      rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_cancel' hlt.le, ← heq]
    have h2 := congrArg Subtype.val (hRi h1)
    rwa [Module.End.pow_restrict, LinearMap.restrict_apply] at h2
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => R ^ n)
  rcases hij.lt_or_gt with hlt | hlt
  · exact key i j hlt heq
  · exact key j i hlt heq.symm

/-- Let `T` be an injective endomorphism of a finitely generated abelian group `A`. Suppose that
for every `a > 0` every `v : A` is annihilated by `p (T ^ a)` for some nonzero integer polynomial
`p` with all coefficients in `{-1, 0, 1}`. Then some positive power of `T` is unipotent:
`(T ^ b - 1) ^ m = 0` for some `b > 0` and some `m`. -/
theorem exists_pow_sub_one_pow_eq_zero {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (T : Module.End ℤ A) (hT : Function.Injective T)
    (h : ∀ a : ℕ, 0 < a → ∀ v : A, ∃ p : Polynomial ℤ, p ≠ 0 ∧ (∀ j, |p.coeff j| ≤ 1) ∧
      Polynomial.aeval (T ^ a) p v = 0) :
    ∃ b : ℕ, 0 < b ∧ ∃ m : ℕ, (T ^ b - 1) ^ m = 0 := by
  set t := Submodule.torsion ℤ A
  have hmaps : ∀ x ∈ t, T x ∈ t := by
    intro x hx
    obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff x).mp hx
    refine (Submodule.mem_torsion_iff _).mpr ⟨n, ?_⟩
    rw [← LinearMap.map_smul_of_tower, hn, map_zero]
  have hback : ∀ x, T x ∈ t → x ∈ t := by
    intro x hx
    obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).mp hx
    refine (Submodule.mem_torsion_iff x).mpr ⟨n, hT ?_⟩
    rw [LinearMap.map_smul_of_tower, hn, map_zero]
  let S := t.mapQ t T hmaps
  have hcomm : S ∘ₗ t.mkQ = t.mkQ ∘ₗ T := t.mapQ_mkQ t T
  have hSinj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H a =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      exact (Submodule.Quotient.mk_eq_zero t).mpr (hback a hx)
  have hS : ∀ a : ℕ, 0 < a → ∃ q : ℤ[X], (∀ μ : ℂ, aeval μ q = 0 → ‖μ‖ < 2) ∧
      aeval (S ^ a) q = 0 := by
    intro a ha
    obtain ⟨q, hq, hqa⟩ := exists_aeval_pow_eq_zero T h a ha
    refine ⟨q, hq, Submodule.linearMap_qext t ?_⟩
    rw [aeval_comp_eq _ _ _ (Module.End.commute_pow_left_of_commute hcomm a), hqa,
      LinearMap.comp_zero, LinearMap.zero_comp]
  obtain ⟨b, hb, m, hm⟩ := exists_pow_sub_one_pow_eq_zero_of_free S hSinj hS
  obtain ⟨e, he, hte⟩ := exists_pow_eq_self_on_torsion T hT hmaps
  refine ⟨b * e, Nat.mul_pos hb he, m + 1, ?_⟩
  set P : ℤ[X] := (X ^ (b * e) - 1) ^ m
  have hdvd : (X ^ b - 1 : ℤ[X]) ^ m ∣ P := by
    refine pow_dvd_pow_of_dvd ?_ m
    simpa [pow_mul] using sub_dvd_pow_sub_pow (X ^ b : ℤ[X]) 1 e
  have hP : aeval S P = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hm
  have hPt : ∀ x, aeval T P x ∈ t := fun x => by
    have := congrArg (· x) (aeval_comp_eq _ _ _ hcomm P)
    simp only [hP, LinearMap.zero_comp, LinearMap.zero_apply, LinearMap.comp_apply] at this
    exact (Submodule.Quotient.mk_eq_zero t).mp this.symm
  have hPT : aeval T P = (T ^ (b * e) - 1) ^ m := by simp [P]
  ext x
  rw [pow_succ', mul_apply_eq_comp, ← hPT]
  have hy := hPt x
  set y := aeval T P x
  have hpow : ∀ n, ((T ^ e) ^ n) y = y := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, hte y hy, ih]
  rw [LinearMap.sub_apply, one_apply_eq_self, mul_comm b e, pow_mul, hpow, sub_self,
    LinearMap.zero_apply]

end MathlibExt.GroupTheory.PolynomialGrowth
