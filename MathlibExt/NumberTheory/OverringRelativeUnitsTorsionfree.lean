/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Relative units of an overring -/

namespace MetaMathlibExt

/-- **The relative unit group of an overring of an integrally closed domain is torsion-free.**
Let $R$ be an integrally closed ring with fraction field $K$ (so $R$ is a domain, since it
embeds in the field $K$). For any ring $T$ between $R$ and $K$, a class in
$T^\times/R^\times$ whose positive power is trivial is trivial.

Source: P. L. Clark, [*Commutative Algebra*](https://web.archive.org/web/20210107203100id_/http://math.uga.edu/~pete/integral2015.pdf),
Chapter 23, Lemma 23.4(a), p. 367. -/
public theorem overring_relative_units_torsionfree (R K : Type*) [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R] (T : Subalgebra R K)
    (q : Tˣ ⧸ (Units.map (algebraMap R T).toMonoidHom).range) (n : ℕ) (hn : 0 < n) :
    q ^ n = 1 → q = 1 := by
  let f := Units.map (algebraMap R T).toMonoidHom
  have lift (v : Tˣ) (hv : v ^ n ∈ f.range) : ∃ r : R, algebraMap R K r = T.val v := by
    obtain ⟨u,hu⟩ := hv
    apply IsIntegrallyClosed.isIntegral_iff.mp
    apply IsIntegral.of_pow hn
    have e : algebraMap R K (u : R) = (T.val v)^n := by
      simpa [f] using congrArg (fun t : Tˣ ↦ T.val (t : T)) hu
    rw [← e]; exact isIntegral_algebraMap
  induction q using QuotientGroup.induction_on with
  | _ v =>
    intro h; change ((v : Tˣ ⧸ f.range)^n = 1) at h
    rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff] at h
    obtain ⟨a,ha⟩ := lift v h
    obtain ⟨b,hb⟩ := lift v⁻¹ (by simpa using f.range.inv_mem h)
    have hab : a*b=1 := (IsFractionRing.injective R K) (by rw [map_mul, ha,hb,map_one]; simp)
    apply (QuotientGroup.eq_one_iff v).mpr
    refine ⟨Units.mkOfMulEqOne a b hab, Units.ext (Subtype.ext ?_)⟩
    exact ha

end MetaMathlibExt
