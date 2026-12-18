/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.Nat.Factorization.Basic
import MathlibExt.AlgebraicGeometry.EllipticCurve.NeronOggShafarevich


/-!
# Torsion points of non-prime-power order are integral

Let W be a Weierstrass curve with coefficients in the ring of integers of a number field K,
and let its base change to K be elliptic. An affine K-point of the base change of finite
order m ≥ 2, where m is not a prime power, has both coordinates in 𝓞 K. At each finite prime,
the subgroup near infinity has only prime-power torsion. Integrality at every finite prime
then gives the assertion over the number field.

Source: Satyabrat Sahoo and Shanta Laishram, *Generalized Fruit Diophantine Equation over
Number Fields*, INTEGERS 26 (2026), Article A21, Theorem 5 (`integers-2026-A21-thm-5`),
quoted from Silverman, *The Arithmetic of Elliptic Curves*.
-/

namespace MetaMathlibExt

@[expose] public section

open NumberField

private theorem torsion_not_primePow_mem_valuationSubring (K : Type*) [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (x y : K) (h : W.toAffine.Nonsingular x y)
    (hm : 2 ≤ addOrderOf (WeierstrassCurve.Affine.Point.some x y h))
    (hpp : ¬ IsPrimePow (addOrderOf (WeierstrassCurve.Affine.Point.some x y h))) :
    x ∈ A ∧ y ∈ A := by
  have hx : x ∈ A := by
    by_contra hx
    let P := WeierstrassCurve.Affine.Point.some x y h
    let S := nearOriginAddSubgroup W A ha₁ ha₂ ha₃ ha₄ ha₆
    have hP : P ∈ S := hx
    have hunit (n : ℕ) (hn : (n : K) ∉ A.nonunits)
        (Q : W.toAffine.Point) (hQ : Q ∈ S) (hnQ : n • Q = 0) : Q = 0 := by
      cases Q with
      | zero => rfl
      | some u v hv =>
          exact (hQ (x_mem_valuationSubring_of_nsmul_eq_zero W A ha₁ ha₂ ha₃ ha₄ ha₆
            hn hv hnQ)).elim
    let m := addOrderOf P
    have hm' : 2 ≤ m := hm
    have hm0 : m ≠ 0 := by omega
    have hm1 : m ≠ 1 := by omega
    have hmnu : (m : K) ∈ A.nonunits := by
      by_contra hnu
      have hz := hunit m hnu P hP (addOrderOf_nsmul_eq_zero P)
      simp [P] at hz
    have hmres : (m : IsLocalRing.ResidueField A) = 0 := by
      have hmmax : (m : A) ∈ IsLocalRing.maximalIdeal A :=
        A.coe_mem_nonunits_iff.mp (by simpa using hmnu)
      simpa using (IsLocalRing.residue_eq_zero_iff (m : A)).mpr hmmax
    let p := ringChar (IsLocalRing.ResidueField A)
    have hpdvd : p ∣ m := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) p m).mp hmres
    have hp0 : p ≠ 0 := by
      intro hp0
      exact hm0 (by simpa [hp0] using hpdvd)
    have hp : p.Prime :=
      (CharP.char_is_prime_or_zero (IsLocalRing.ResidueField A) p).resolve_right hp0
    let n : ℕ := ordCompl[p] m
    have hn : (n : K) ∉ A.nonunits := by
      intro hnu
      have hnmax : (n : A) ∈ IsLocalRing.maximalIdeal A :=
        A.coe_mem_nonunits_iff.mp (by simpa using hnu)
      have hnres : (n : IsLocalRing.ResidueField A) = 0 := by
        simpa using (IsLocalRing.residue_eq_zero_iff (n : A)).mpr hnmax
      exact Nat.not_dvd_ordCompl hp hm0
        ((CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) p _).mp hnres)
    have hz : ordProj[p] m • P = 0 := by
      apply hunit (ordCompl[p] m) hn _ (S.nsmul_mem hP _)
      rw [← mul_smul, Nat.mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
      exact addOrderOf_nsmul_eq_zero P
    have hdvd : m ∣ ordProj[p] m := addOrderOf_dvd_of_nsmul_eq_zero hz
    have hk : 0 < m.factorization p := by
      by_contra hk
      have hk0 : m.factorization p = 0 := by omega
      exact hm1 (Nat.dvd_one.mp (by simpa [hk0] using hdvd))
    exact hpp (((isPrimePow_nat_iff _).mpr ⟨p, m.factorization p, hp, hk, rfl⟩).dvd hdvd hm1)
  exact ⟨hx, y_mem_valuationSubring_of_x_mem W A ha₁ ha₂ ha₃ ha₄ ha₆ h.1 hx⟩

/-- **Torsion points of non-prime-power order are integral.** Let $K$ be a number field with ring
of integers $\mathcal{O}_K$, and let $E$ be a Weierstrass curve with coefficients in
$\mathcal{O}_K$ whose base change to $K$ is an elliptic curve. If $P = (x, y) \in E(K)$ is a
point of finite order $m \ge 2$ and $m$ is not a prime power, then $x$ and $y$ lie in
$\mathcal{O}_K$.

Source: Satyabrat Sahoo and Shanta Laishram, *Generalized Fruit Diophantine Equation over
Number Fields*, INTEGERS 26 (2026), Article A21, Theorem 5 (`integers-2026-A21-thm-5`),
quoted from Silverman, *The Arithmetic of Elliptic Curves*. -/
public theorem weierstrass_torsion_not_primePow_integral (K : Type*) [Field K]
    [NumberField K] [DecidableEq K] (W : WeierstrassCurve (𝓞 K)) [(W.baseChange K).IsElliptic]
    (x y : K) (h : (W.baseChange K).toAffine.Nonsingular x y)
    (hm : 2 ≤ addOrderOf (WeierstrassCurve.Affine.Point.some x y h))
    (hpp : ¬ IsPrimePow (addOrderOf (WeierstrassCurve.Affine.Point.some x y h))) :
    x ∈ Set.range (algebraMap (𝓞 K) K) ∧ y ∈ Set.range (algebraMap (𝓞 K) K) := by
  have hv (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
      v.valuation K x ≤ 1 ∧ v.valuation K y ≤ 1 := by
    let A := (v.valuation K).valuationSubring
    have ha (a : 𝓞 K) : algebraMap (𝓞 K) K a ∈ A := v.valuation_le_one a
    exact torsion_not_primePow_mem_valuationSubring K (W.baseChange K) A
      (ha W.a₁) (ha W.a₂) (ha W.a₃) (ha W.a₄) (ha W.a₆) x y h hm hpp
  exact ⟨IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x
    (fun v => (hv v).1),
    IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K y (fun v => (hv v).2)⟩

end

end MetaMathlibExt
