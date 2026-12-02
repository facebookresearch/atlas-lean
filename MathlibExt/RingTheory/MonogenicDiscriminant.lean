/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Discriminant

/-!
# A squarefree discriminant criterion for a single generator

The proof is adapted from the repository's formalization of Lenny Jones,
*Monogenic strictly-Perron polynomials* (2025), arXiv:2508.18946v1.
-/

open scoped Matrix

/-- If the absolute discriminant of the first `n` powers of `t` is `p ^ k` times a
squarefree integer, and `p * z ∈ ℤ[t]` implies `z ∈ ℤ[t]` for every `z`, then
`ℤ[t]` equals the ambient ring. Here `n` is the rank over `ℤ`, and `p` is any natural number. -/
public theorem Algebra.adjoin_eq_top_of_squarefree_discr {S : Type*} [CommRing S]
    {n : ℕ} (b : Module.Basis (Fin n) ℤ S) (t : S) (p k : ℕ)
    (G : ℤ) (hG : Squarefree G)
    (hdisc : |Algebra.discr ℤ (fun i : Fin n ↦ t ^ (i : ℕ))| = (p : ℤ) ^ k * G)
    (hs : ∀ z : S, (p : S) * z ∈ Algebra.adjoin ℤ {t} → z ∈ Algebra.adjoin ℤ {t}) :
    Algebra.adjoin ℤ {t} = ⊤ := by
  let v : Fin n → S := fun i ↦ t ^ (i : ℕ)
  let d : ℤ := (b.toMatrix v).det
  have hchange : Algebra.discr ℤ v = d ^ 2 * Algebra.discr ℤ b := by
    conv_lhs => rw [← b.toMatrix_map_vecMul v]
    exact Algebra.discr_of_matrix_vecMul b (b.toMatrix v)
  have hsq : d * d ∣ (p : ℤ) ^ k * G := by
    rw [← hdisc, dvd_abs]
    change d * d ∣ Algebra.discr ℤ v
    rw [hchange, pow_two]
    exact dvd_mul_right _ _
  have hd : d ∣ (p : ℤ) ^ k := hG.dvd_of_squarefree_of_mul_dvd_mul_left hsq
  obtain ⟨e, he⟩ := hd
  refine Algebra.eq_top_iff.mpr fun z ↦ ?_
  let c := Matrix.cramer (b.toMatrix v) (b.repr z)
  have hcomb : b.constr ℕ v (b.equivFun.symm c) = d • z := by
    apply b.equivFun.injective
    calc
      b.equivFun (b.constr ℕ v (b.equivFun.symm c)) = b.toMatrix v *ᵥ c := by
        rw [b.equivFun_apply, b.toMatrix_eq_toMatrix_constr,
          ← LinearMap.toMatrix_mulVec_repr b b (b.constr ℕ v) (b.equivFun.symm c),
          ← b.equivFun_apply, LinearEquiv.apply_symm_apply]
      _ = d • b.equivFun z := Matrix.mulVec_cramer _ _
      _ = b.equivFun (d • z) := (map_smul _ _ _).symm
  have hz : d • z ∈ Algebra.adjoin ℤ {t} := by
    rw [← hcomb, b.constr_apply_fintype ℕ]
    refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ ?_ _
    exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ t) _
  have hzpow : (p : S) ^ k * z ∈ Algebra.adjoin ℤ {t} := by
    have hez := (Algebra.adjoin ℤ {t}).smul_mem hz e
    rw [← mul_smul, mul_comm e d, ← he] at hez
    simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast] using hez
  have hs_pow (j : ℕ) (hj : (p : S) ^ j * z ∈ Algebra.adjoin ℤ {t}) :
      z ∈ Algebra.adjoin ℤ {t} := by
    induction j with
    | zero => simpa only [pow_zero, one_mul] using hj
    | succ j ih =>
      exact ih (hs _ (by simpa only [pow_succ', mul_assoc] using hj))
  exact hs_pow k hzpow
