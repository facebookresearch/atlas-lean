/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight

/-!
# Partial derivatives of multivariate polynomials

The results come from the upstream formalization of Yang, Yu and Zhu's paper *Nonrational
varieties with unirational parametrizations of coprime degrees* (arXiv:2508.03623v2),
`FormalizedPapers/AlgebraicGeometry/YangYuZhu/CoprimeCubicFamily/Construction.lean`.
-/

public section

open scoped BigOperators

namespace MvPolynomial

/-- A nonzero partial derivative has strictly smaller total degree than the original polynomial. -/
theorem totalDegree_pderiv_lt {K ι : Type*} [CommSemiring K]
    (p : MvPolynomial ι K) (i : ι) (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hs (d : ι →₀ ℕ) (hd : d ∈ (pderiv i p).support) : d.degree < p.totalDegree := by
    have hc : p.coeff (d + Finsupp.single i 1) ≠ 0 := by
      have hh := mem_support_iff.mp hd
      rw [coeff_pderiv] at hh
      exact left_ne_zero_of_mul hh
    have hb := le_totalDegree (mem_support_iff.mpr hc)
    change (d + Finsupp.single i 1).degree ≤ p.totalDegree at hb
    simpa using (show d.degree < (d + Finsupp.single i 1).degree by simp).trans_le hb
  obtain ⟨d, hd⟩ := support_nonempty.mpr hp
  have hpos : 0 < p.totalDegree := (Nat.zero_le d.degree).trans_lt (hs d hd)
  exact (Finset.sup_lt_iff hpos).mpr hs

/-- Over a characteristic-zero domain, all partial derivatives vanish exactly when the polynomial
is the constant given by its coefficient at zero. The iff form also appears in this repository's
formalization of Mukhina and Pogudin's paper *Projecting dynamical systems via a support bound* (arXiv:2501.13680v1),
`FormalizedPapers/Dynamics/MukhinaPogudin2025/SupportBound/GenericSharpness.lean`. -/
theorem pderiv_all_eq_zero_iff {K ι : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (p : MvPolynomial ι K) : (∀ i, pderiv i p = 0) ↔ p = C (p.coeff 0) := by
  refine ⟨?_, fun h i => h ▸ pderiv_C⟩
  intro h
  classical
  ext d
  by_cases hd : d = 0
  · simp [hd]
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! hi
    exact hd (Finsupp.ext hi)
  have he : d - Finsupp.single i 1 + Finsupp.single i 1 = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have hs : (d - Finsupp.single i 1 : ι →₀ ℕ) i + 1 = d i := by
    have hh := congrArg (fun x : ι →₀ ℕ => x i) he
    simpa using hh
  have hh := congrArg (fun q : MvPolynomial ι K => q.coeff (d - Finsupp.single i 1)) (h i)
  rw [coeff_pderiv, he] at hh
  have ht : p.coeff d = 0 := by
    have hz : (((d - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ) : K) + 1 ≠ 0 := by
      exact_mod_cast (show (d - Finsupp.single i 1 : ι →₀ ℕ) i + 1 ≠ 0 from hs ▸ hi)
    change p.coeff d * (↑((d - Finsupp.single i 1 : ι →₀ ℕ) i) + 1) = 0 at hh
    exact (mul_eq_zero.mp hh).resolve_right hz
  simp [ht, Ne.symm hd]

/-- Chain rule for substituting a finite family of multivariate polynomials into a polynomial: the derivative in `j` of `q(P)` is the sum over `i` of the substituted `i`th derivative of `q` times the `j`th derivative of `P i`.
A complex-coefficient version appears in the upstream formalization of Fan, Huang, Bao,
Zhuan-Sun and Li's paper *The spectral symmetry of weakly irreducible nonnegative tensors and
connected hypergraphs* (arXiv:1704.08799v3),
`FormalizedPapers/LinearAlgebra/FanEtAl2017/TensorSpectralSymmetry/Main.lean`. -/
theorem pderiv_aeval {K ι σ : Type*} [CommRing K] [Fintype ι]
    (P : ι → MvPolynomial σ K) (q : MvPolynomial ι K) (j : σ) :
    pderiv j (aeval P q) = ∑ i, aeval P (pderiv i q) * pderiv j (P i) := by
  classical
  let : Algebra (MvPolynomial ι K) (MvPolynomial σ K) :=
    (aeval (R := K) P).toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial ι K) (MvPolynomial σ K) :=
    IsScalarTower.of_algHom (aeval (R := K) P)
  let D (i : ι) : Derivation K (MvPolynomial ι K) (MvPolynomial σ K) :=
    pderiv j (P i) • (Algebra.linearMap (MvPolynomial ι K) (MvPolynomial σ K)).compDer (pderiv i)
  have h : (pderiv j).compAlgebraMap (MvPolynomial ι K) = ∑ i, D i := by
    apply derivation_ext
    intro i
    rw [Derivation.compAlgebraMap_apply]
    simp [D, Derivation.coe_comp, Algebra.linearMap_apply, Pi.single_apply, apply_ite, RingHom.algebraMap_toAlgebra]
  have hq := DFunLike.congr_fun h q
  rw [Derivation.compAlgebraMap_apply] at hq
  simpa [D, Derivation.coe_comp, Derivation.coe_sum_linearMap, Algebra.linearMap_apply,
    RingHom.algebraMap_toAlgebra, mul_comm] using hq

end MvPolynomial
