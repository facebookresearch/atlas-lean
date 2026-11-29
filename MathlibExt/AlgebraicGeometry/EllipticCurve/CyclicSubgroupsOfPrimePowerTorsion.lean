/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionCardinality
public import MathlibExt.NumberTheory.ArithmeticFunction.DedekindPsi
public import MathlibExt.GroupTheory.CyclicAddSubgroupCount

/-!
# Cyclic subgroups of prime-power order on an elliptic curve

Let `W` be an elliptic curve over a field `F`, let `K` be an algebraically closed field over `F`
and let `ℓ` be a prime with `ℓ ≠ 0` in `K`. For `m ≥ 1`, the group `W(K)` has exactly `ψ(ℓ^m)`
cyclic subgroups of order `ℓ^m` (`WeierstrassCurve.natCard_isAddCyclic_addSubgroup_eq_dedekindPsi`),
where `ψ` is the Dedekind psi function; separately, `ψ(ℓ^m) = ℓ^m + ℓ^(m-1)`
(`ArithmeticFunction.dedekindPsi_prime_pow`).

The count is group theory, from two general statements in
`MathlibExt.GroupTheory.CyclicAddSubgroupCount`: the number of cyclic subgroups of order `n`, times
`φ(n)`, is the number of elements of order `n` (`AddSubgroup.natCard_isAddCyclic_mul_totient`), and
for a prime `p`, the elements of order `p^(m+1)` are the `p^(m+1)`-torsion elements that are not
`p^m`-torsion
(`natCard_addOrderOf_eq_prime_pow_succ`).

For the curve, `#W(K)[n] = n²` for `n ≠ 0` in `K` (`WeierstrassCurve.card_torsion_of_isAlgClosed`),
so `W(K)` has `ℓ^(2m) - ℓ^(2m-2)` points of order `ℓ^m`, and dividing by
`φ(ℓ^m) = ℓ^(m-1) (ℓ - 1)` gives `ℓ^(m-1) (ℓ + 1)`.

`ZMod.natCard_isAddCyclic_addSubgroup_prod_eq_dedekindPsi` is the same count in `ℤ/n × ℤ/n`; the
proof here avoids the isomorphism `W(K)[n] ≃+ ℤ/n × ℤ/n` and counts points of order `ℓ^m` instead.

## References

* A. Costache, B. Feigon, K. Lauter, M. Massierer, A. Puskás, *Ramanujan graphs in cryptography*,
  in *Research Directions in Number Theory (Women in Numbers IV)*, Springer, 2019;
  doi:10.1007/978-3-030-19478-9_1; arXiv:1806.05709v2, Lemma 4.6, p. 11 (stated for
  `ℤ/ℓ^m × ℤ/ℓ^m`), with `E[k] ≅ ℤ/k × ℤ/k` for `k` prime to the characteristic (§4, first
  paragraph, pp. 9–10); Corollary 4.8, p. 12, is the isogeny form.
-/

@[expose] public section

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed K] [DecidableEq K]
  (W : WeierstrassCurve F) [W.IsElliptic]

omit [IsAlgClosed K] [DecidableEq K] in
private theorem natCast_pow_ne_zero {ℓ : ℕ} (hℓ : (ℓ : K) ≠ 0) (k : ℕ) : ((ℓ ^ k : ℕ) : K) ≠ 0 := by
  rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ

/-- The points of order `ℓ^(k+1)` number `ℓ^(2k+2) - ℓ^(2k)`. -/
private theorem natCard_addOrderOf_eq_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0)
    (k : ℕ) :
    Nat.card {P : (Affine.baseChange W K).Point // addOrderOf P = ℓ ^ (k + 1)} =
      (ℓ ^ (k + 1)) ^ 2 - (ℓ ^ k) ^ 2 := by
  have hcard := card_torsion_of_isAlgClosed (K := K) W (natCast_pow_ne_zero hℓK (k + 1))
  have : Finite (Submodule.torsionBy ℤ (Affine.baseChange W K).Point ((ℓ ^ (k + 1) : ℕ) : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (pow_ne_zero _ hℓ.ne_zero))
  rw [natCard_addOrderOf_eq_prime_pow_succ hℓ k, hcard,
    card_torsion_of_isAlgClosed (K := K) W (natCast_pow_ne_zero hℓK k)]

/-- **Cyclic subgroups of prime-power order.** Let `W` be an elliptic curve over a field `F`, `K`
an algebraically closed field over `F`, `ℓ` a prime with `ℓ ≠ 0` in `K`, and `m ≥ 1`. The number
of cyclic subgroups of order `ℓ^m` of the group `W(K)` of `K`-points of `W` is
`ArithmeticFunction.dedekindPsi (ℓ ^ m)`. -/
theorem natCard_isAddCyclic_addSubgroup_eq_dedekindPsi {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0)
    {m : ℕ} (hm : 0 < m) :
    Nat.card {H : AddSubgroup (Affine.baseChange W K).Point //
      IsAddCyclic H ∧ Nat.card H = ℓ ^ m} = ArithmeticFunction.dedekindPsi (ℓ ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hn : ℓ ^ (k + 1) ≠ 0 := pow_ne_zero _ hℓ.ne_zero
  have hord := natCard_addOrderOf_eq_prime_pow (K := K) W hℓ hℓK k
  have : Finite {P : (Affine.baseChange W K).Point // addOrderOf P = ℓ ^ (k + 1)} := by
    have hcard := card_torsion_of_isAlgClosed (K := K) W (natCast_pow_ne_zero hℓK (k + 1))
    have : Finite (Submodule.torsionBy ℤ (Affine.baseChange W K).Point
        ((ℓ ^ (k + 1) : ℕ) : ℤ)) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hn)
    refine Finite.of_injective (fun P => (⟨P.1, ?_⟩ : Submodule.torsionBy ℤ
      (Affine.baseChange W K).Point ((ℓ ^ (k + 1) : ℕ) : ℤ))) ?_
    · have h0 := addOrderOf_nsmul_eq_zero P.1
      rw [P.2] at h0
      rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
      exact h0
    · intro P Q h
      exact Subtype.ext (Subtype.mk.inj h)
  have key := AddSubgroup.natCard_isAddCyclic_mul_totient
    (G := (Affine.baseChange W K).Point) hn
  rw [hord, Nat.totient_prime_pow hℓ (Nat.succ_pos k)] at key
  rw [ArithmeticFunction.dedekindPsi_prime_pow hℓ (Nat.succ_pos k)]
  have hpos : 0 < ℓ ^ (k + 1 - 1) * (ℓ - 1) :=
    Nat.mul_pos (pow_pos hℓ.pos _) (Nat.sub_pos_of_lt hℓ.one_lt)
  refine Nat.eq_of_mul_eq_mul_right hpos (key.trans ?_)
  obtain ⟨q, rfl⟩ : ∃ q, ℓ = q + 1 := ⟨ℓ - 1, (Nat.sub_add_cancel hℓ.pos).symm⟩
  simp only [Nat.succ_sub_one] at key ⊢
  have h : ((q + 1) ^ (k + 1)) ^ 2 = ((q + 1) ^ k) ^ 2 + (q + 1) ^ k * (q + 1 + 1) *
      ((q + 1) ^ k * q) := by ring
  rw [h, Nat.add_sub_cancel_left]

end WeierstrassCurve
