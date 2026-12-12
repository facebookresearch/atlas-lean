/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # The exponent of a linear factor in the minimal polynomial -/

open Module LinearMap Polynomial

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Minimal-polynomial root multiplicity and the generalized eigenspace.**
Let $T$ be an endomorphism of a finite-dimensional vector space over a field, and let $a$ be
an eigenvalue. The multiplicity of $a$ in the minimal polynomial is the first index where
$\ker((T-aI)^m)$ reaches the maximal generalized eigenspace at $a$. It is the least positive
integer $m$ for which $(T-aI)^m$ kills that entire subspace.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§8B, Exercise 6, p. 316](https://linear.axler.net/LADR4e.pdf#page=330), for an eigenvalue on a
nonzero finite-dimensional real or complex space. The arbitrary-field extension and the formulation
by the kernel stabilization index are derived here. -/
public theorem maxGenEigenspaceIndex_eq_rootMultiplicity_minpoly (T : End K V) (a : K)
    (ha : T.HasEigenvalue a) :
    let r := (minpoly K T).rootMultiplicity a
    T.maxGenEigenspaceIndex a = r ∧ IsLeast {m : ℕ | 0 < m ∧
      ∀ x ∈ T.maxGenEigenspace a, ((T - a • 1) ^ m) x = 0} r := by
  classical
  intro r
  let L : K[X] := X - C a
  let N := T - a • (1 : End K V)
  have eL : aeval T L = N := by simp [L, N, Algebra.algebraMap_eq_smul_one]
  have hp := minpoly.ne_zero (LinearMap.isIntegral T)
  obtain ⟨q, hq, hc⟩ := (minpoly K T).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  change minpoly K T = L ^ r * q at hq
  have hc' : IsCoprime L q := ((irreducible_X_sub_C a).isCoprime_or_dvd q).resolve_right hc
  have ann : aeval T (L ^ r * q) = 0 := hq ▸ minpoly.aeval K T
  have ann' : aeval T (q * L ^ r) = 0 := by rw [mul_comm, ann]
  -- For a generalized eigenvector x, both q(T) and a power of N kill N^r x.
  -- The two annihilating polynomials are coprime, so this vector is zero.
  have kill (x) (hx : x ∈ T.maxGenEigenspace a) : (N ^ r) x = 0 := by
    obtain ⟨j, hj⟩ := (T.mem_maxGenEigenspace a x).mp hx
    have dis := Polynomial.disjoint_ker_aeval_of_isCoprime T (hc'.pow_left (m := j))
    apply Submodule.disjoint_def.mp dis ((N ^ r) x)
    · change aeval T (L ^ j) ((N ^ r) x) = 0
      rw [map_pow, eL, ← mul_apply_eq_comp, ← pow_add, Nat.add_comm, pow_add, mul_apply_eq_comp]
      rw [show (N ^ j) x = 0 from hj, map_zero]
    · apply LinearMap.mem_ker.mpr
      have he := DFunLike.congr_fun ann' x
      simpa only [map_mul, map_pow, eL, mul_apply_eq_comp, LinearMap.zero_apply] using he
  -- Since q(T) maps into the generalized eigenspace, any such m gives an annihilator L^m q.
  have least (m : ℕ) (hm : ∀ x ∈ T.maxGenEigenspace a, (N ^ m) x = 0) : r ≤ m := by
    have hqmem (y : V) : aeval T q y ∈ T.maxGenEigenspace a := by
      apply (T.mem_maxGenEigenspace ..).mpr
      exact ⟨r, by simpa only [map_mul, map_pow, eL, mul_apply_eq_comp, LinearMap.zero_apply] using
        DFunLike.congr_fun ann y⟩
    have hvan : aeval T (L ^ m * q) = 0 := by
      ext y; simpa only [map_mul, map_pow, eL, mul_apply_eq_comp, LinearMap.zero_apply] using
        hm (aeval T q y) (hqmem y)
    have hd := minpoly.dvd K T hvan
    rw [hq] at hd
    have hq0 : q ≠ 0 := fun he => hp (by rw [hq, he, mul_zero])
    exact (pow_dvd_pow_iff (X_sub_C_ne_zero a) (irreducible_X_sub_C a).not_isUnit).mp
      ((mul_dvd_mul_iff_right hq0).mp hd)
  have hr : T.maxGenEigenspace a ≤ T.genEigenspace a r :=
    fun x hx => mem_genEigenspace_nat.mpr (kill x hx)
  constructor
  · apply le_antisymm
    · apply Nat.sInf_le; intro j hj
      change T.genEigenspace a r = T.genEigenspace a j
      exact le_antisymm ((T.genEigenspace a).monotone (by exact_mod_cast hj))
        ((T.genEigenspace_le_maximal a j).trans hr)
    · apply least; intro x hx
      rw [T.maxGenEigenspace_eq a] at hx
      exact mem_genEigenspace_nat.mp hx
  · refine ⟨⟨(rootMultiplicity_pos hp).2 (isRoot_of_hasEigenvalue ha), kill⟩, ?_⟩
    exact fun m hm => least m hm.2

end Module.End
