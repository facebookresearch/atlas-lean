/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.CyclicSubgroupsOfPrimePowerTorsion
public import MathlibExt.GroupTheory.FiniteAbelian.CyclicOfTorsionPrime
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.AlgebraicGeometry.EllipticCurve.FunctionFieldPullback

/-!
# Subgroups of prime-power order on an elliptic curve

Let `W` be an elliptic curve over a field `F`, let `K` be an algebraically closed field over `F`
and let `ℓ` be a prime with `ℓ ≠ 0` in `K`. For every `m`, the group `W(K)` has exactly `σ₁(ℓ^m)`
subgroups of order `ℓ^m` (`WeierstrassCurve.natCard_addSubgroup_eq_sigma_one`); separately,
`σ₁(ℓ^m) = 1 + ℓ + ⋯ + ℓ^m` (`ArithmeticFunction.sigma_one_apply_prime_pow`).

## Proof

Write `N(m)` for the number of subgroups of order `ℓ^m`. `N(0) = 1`, and every subgroup of order
`ℓ` is cyclic, so `N(1) = ψ(ℓ) = ℓ + 1` by
`WeierstrassCurve.natCard_isAddCyclic_addSubgroup_eq_dedekindPsi`. For `m ≥ 0`, a subgroup `H` of
order `ℓ^(m+2)` is either cyclic, and there are `ψ(ℓ^(m+2))` of those, or not cyclic. A noncyclic
`H` has more than `ℓ` points killed by `ℓ` (`isAddCyclic_of_natCard_torsionBy_prime_le`), and these
lie in `W(K)[ℓ]`, which has `ℓ²` points, so `H` contains `W(K)[ℓ]`. Multiplication by `ℓ` is
surjective on `W(K)` with kernel `W(K)[ℓ]`, so `H ↦ ℓ H` is a bijection from the noncyclic subgroups
of order `ℓ^(m+2)` onto the subgroups of order `ℓ^m`, with inverse the preimage under `[ℓ]`.
Hence `N(m+2) = ψ(ℓ^(m+2)) + N(m)`, which sums to `1 + ℓ + ⋯ + ℓ^m`.

## References

* A. Costache, B. Feigon, K. Lauter, M. Massierer, A. Puskás, *Ramanujan graphs in cryptography*,
  in *Research Directions in Number Theory (Women in Numbers IV)*, Springer, 2019;
  doi:10.1007/978-3-030-19478-9_1; arXiv:1806.05709v2, Lemma 4.6 and Remark 4.7, pp. 11–12
  (stated for `ℤ/ℓ^m × ℤ/ℓ^m`; the count is `σ₁(ℓ^m)`), with `E[k] ≅ ℤ/k × ℤ/k` for `k` prime to the
  characteristic (§4, first paragraph, pp. 9–10); Corollary 4.8, p. 12, is the isogeny form.
-/

@[expose] public section

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed K] [DecidableEq K]
  (W : WeierstrassCurve F) [W.IsElliptic]

/-- Multiplication by `ℓ` on the group of points `W(K)`. -/
private noncomputable abbrev pointMulHom (ℓ : ℕ) :
    (Affine.baseChange W K).Point →+ (Affine.baseChange W K).Point :=
  ℓ • AddMonoidHom.id _

omit [IsAlgClosed K] [W.IsElliptic] in
private theorem mem_ker_pointMulHom_iff (ℓ : ℕ) (P : (Affine.baseChange W K).Point) :
    P ∈ (pointMulHom (K := K) W ℓ).ker ↔ ℓ • P = 0 := Iff.rfl

omit [IsAlgClosed K] [W.IsElliptic] in
/-- The kernel of `[ℓ]` is the `ℓ`-torsion. -/
private theorem natCard_ker_pointMulHom (ℓ : ℕ) :
    Nat.card (pointMulHom (K := K) W ℓ).ker =
      Nat.card (Submodule.torsionBy ℤ (Affine.baseChange W K).Point (ℓ : ℤ)) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun P => by
    rw [mem_ker_pointMulHom_iff, Submodule.mem_torsionBy_iff, natCast_zsmul])

private theorem natCard_ker_pointMulHom_eq {ℓ : ℕ} (hℓK : (ℓ : K) ≠ 0) :
    Nat.card (pointMulHom (K := K) W ℓ).ker = ℓ ^ 2 := by
  rw [natCard_ker_pointMulHom]
  exact card_torsion_of_isAlgClosed W hℓK

private theorem pointMulHom_surjective {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    Function.Surjective (pointMulHom (K := K) W ℓ) := fun P => by
  obtain ⟨Q, hQ⟩ := Affine.Point.exists_zsmul_eq_of_isAlgClosed (W.baseChange K)
    (n := (ℓ : ℤ)) (by exact_mod_cast hℓ) P
  exact ⟨Q, by rw [natCast_zsmul] at hQ; exact hQ⟩

omit [IsAlgClosed K] [W.IsElliptic] in
/-- For `H` containing the kernel of `[ℓ]`, `#H = #(ℓ H) · #ker [ℓ]`. -/
private theorem natCard_eq_natCard_map_pointMulHom_mul (ℓ : ℕ)
    {H : AddSubgroup (Affine.baseChange W K).Point} (hH : (pointMulHom (K := K) W ℓ).ker ≤ H) :
    Nat.card H =
      Nat.card (H.map (pointMulHom (K := K) W ℓ)) * Nat.card (pointMulHom (K := K) W ℓ).ker := by
  let ψ := (pointMulHom (K := K) W ℓ).comp H.subtype
  have hrange : ψ.range = H.map (pointMulHom (K := K) W ℓ) := by
    ext P
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hker : Nat.card ψ.ker = Nat.card (pointMulHom (K := K) W ℓ).ker :=
    Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hH y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv, hrange, hker]

/-- A noncyclic subgroup of order `ℓ^m` contains the `ℓ`-torsion `W(K)[ℓ]`. -/
private theorem ker_pointMulHom_le_of_not_isAddCyclic {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0)
    {m : ℕ} {H : AddSubgroup (Affine.baseChange W K).Point} (hcard : Nat.card H = ℓ ^ m)
    (hcyc : ¬IsAddCyclic H) : (pointMulHom (K := K) W ℓ).ker ≤ H := by
  have hlt : ℓ < Nat.card (Submodule.torsionBy ℤ H (ℓ : ℤ)) := by
    by_contra h
    exact hcyc (isAddCyclic_of_natCard_torsionBy_prime_le hℓ hcard (not_lt.mp h))
  set T := (pointMulHom (K := K) W ℓ).ker ⊓ H
  have hT : Nat.card T = Nat.card (Submodule.torsionBy ℤ H (ℓ : ℤ)) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨x.1, x.2.2⟩, ?_⟩
        invFun := fun y => ⟨y.1.1, ?_, y.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · have hx : ℓ • (x.1 : (Affine.baseChange W K).Point) = 0 := x.2.1
      rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
      exact Subtype.ext hx
    · have hy := (Submodule.mem_torsionBy_iff _ _).mp y.2
      rw [natCast_zsmul] at hy
      exact congrArg Subtype.val hy
  have hfin : Finite (pointMulHom (K := K) W ℓ).ker := Nat.finite_of_card_ne_zero (by
    rw [natCard_ker_pointMulHom_eq W hℓK]; exact pow_ne_zero _ hℓ.ne_zero)
  have hdvd : Nat.card T ∣ ℓ ^ 2 := by
    rw [← natCard_ker_pointMulHom_eq W hℓK]
    exact AddSubgroup.card_dvd_of_le inf_le_left
  obtain ⟨j, hj, hTj⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
  have hℓ2 := hℓ.two_le
  have hj2 : j = 2 := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with h | h | h
    · rw [hT, h, pow_zero] at hTj; omega
    · rw [hT, h, pow_one] at hTj; omega
    · exact h
  have heq : T = (pointMulHom (K := K) W ℓ).ker := AddSubgroup.eq_of_le_of_card_ge inf_le_left (by
    rw [natCard_ker_pointMulHom_eq W hℓK, hTj, hj2])
  rw [← heq]
  exact inf_le_right

/-- A subgroup containing `W(K)[ℓ]` is not cyclic. -/
private theorem not_isAddCyclic_of_ker_pointMulHom_le {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0)
    {H : AddSubgroup (Affine.baseChange W K).Point} [Finite H]
    (hH : (pointMulHom (K := K) W ℓ).ker ≤ H) : ¬IsAddCyclic H := by
  intro hcyc
  classical
  have : Fintype H := Fintype.ofFinite H
  have hle := IsAddCyclic.card_nsmul_eq_zero_le (α := H) (n := ℓ) hℓ.pos
  have hge : ℓ ^ 2 ≤ (Finset.univ.filter fun a : H => ℓ • a = 0).card := by
    rw [← natCard_ker_pointMulHom_eq W hℓK, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective (fun x => ⟨⟨x.1, hH x.2⟩, Subtype.ext x.2⟩)
      fun a b h => Subtype.ext (by
        simpa using congrArg
          (fun y : {a : H // ℓ • a = 0} => ((y.1 : H) : (Affine.baseChange W K).Point)) h)
  have := hge.trans hle
  rw [sq] at this
  exact absurd (Nat.le_of_mul_le_mul_right (by simpa using this) hℓ.pos) (not_le.mpr hℓ.one_lt)

/-- The noncyclic subgroups of order `ℓ^(m+2)` correspond to the subgroups of order `ℓ^m`, by
`H ↦ ℓ H`. -/
private noncomputable def notCyclicEquiv {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0) (m : ℕ) :
    {H : AddSubgroup (Affine.baseChange W K).Point //
        ¬IsAddCyclic H ∧ Nat.card H = ℓ ^ (m + 2)} ≃
      {H : AddSubgroup (Affine.baseChange W K).Point // Nat.card H = ℓ ^ m} where
  toFun H := ⟨H.1.map (pointMulHom (K := K) W ℓ), by
    rcases H with ⟨H, hcyc, hc⟩
    have hle := ker_pointMulHom_le_of_not_isAddCyclic W hℓ hℓK hc hcyc
    have h := natCard_eq_natCard_map_pointMulHom_mul W ℓ hle
    rw [hc, natCard_ker_pointMulHom_eq W hℓK, pow_add] at h
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos hℓ.pos 2) h).symm⟩
  invFun H' := ⟨H'.1.comap (pointMulHom (K := K) W ℓ), by
    have hle : (pointMulHom (K := K) W ℓ).ker ≤ H'.1.comap (pointMulHom (K := K) W ℓ) :=
      AddSubgroup.ker_le_comap _ _
    have h := natCard_eq_natCard_map_pointMulHom_mul W ℓ hle
    rw [AddSubgroup.map_comap_eq_self_of_surjective (pointMulHom_surjective W hℓ.ne_zero), H'.2,
      natCard_ker_pointMulHom_eq W hℓK, ← pow_add] at h
    have : Finite (H'.1.comap (pointMulHom (K := K) W ℓ)) :=
      Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ hℓ.ne_zero)
    exact ⟨not_isAddCyclic_of_ker_pointMulHom_le W hℓ hℓK hle, h⟩⟩
  left_inv H := by
    have hle := ker_pointMulHom_le_of_not_isAddCyclic W hℓ hℓK H.2.2 H.2.1
    refine Subtype.ext ?_
    change (H.1.map _).comap _ = H.1
    rw [AddSubgroup.comap_map_eq, sup_eq_left.mpr hle]
  right_inv H' := Subtype.ext (AddSubgroup.map_comap_eq_self_of_surjective
    (pointMulHom_surjective W hℓ.ne_zero) H'.1)

/-- Splitting the subgroups of order `n` into the cyclic and the noncyclic ones. -/
private noncomputable def cyclicSumEquiv (n : ℕ) :
    {H : AddSubgroup (Affine.baseChange W K).Point // Nat.card H = n} ≃
      {H : AddSubgroup (Affine.baseChange W K).Point // IsAddCyclic H ∧ Nat.card H = n} ⊕
        {H : AddSubgroup (Affine.baseChange W K).Point // ¬IsAddCyclic H ∧ Nat.card H = n} := by
  classical
  exact
    { toFun := fun H => if h : IsAddCyclic H.1 then .inl ⟨H.1, h, H.2⟩ else .inr ⟨H.1, h, H.2⟩
      invFun := fun s => s.elim (fun H => ⟨H.1, H.2.2⟩) (fun H => ⟨H.1, H.2.2⟩)
      left_inv := fun H => by
        by_cases h : IsAddCyclic H.1 <;> simp [h]
      right_inv := fun s => by
        rcases s with ⟨H, hc, hn⟩ | ⟨H, hc, hn⟩
        · exact dite_eq_left hc
        · exact dite_eq_right hc }

/-- `N(m+2) = ψ(ℓ^(m+2)) + N(m)`, with all three counts finite once `N(m)` is nonzero. -/
private theorem natCard_addSubgroup_prime_pow_add_two {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0)
    (m : ℕ) (hm : Nat.card {H : AddSubgroup (Affine.baseChange W K).Point //
      Nat.card H = ℓ ^ m} ≠ 0) :
    Nat.card {H : AddSubgroup (Affine.baseChange W K).Point // Nat.card H = ℓ ^ (m + 2)} =
      ArithmeticFunction.dedekindPsi (ℓ ^ (m + 2)) +
        Nat.card {H : AddSubgroup (Affine.baseChange W K).Point // Nat.card H = ℓ ^ m} := by
  have hc := natCard_isAddCyclic_addSubgroup_eq_dedekindPsi (K := K) W hℓ hℓK (m := m + 2)
    (by omega)
  have hψ : ArithmeticFunction.dedekindPsi (ℓ ^ (m + 2)) ≠ 0 := by
    rw [ArithmeticFunction.dedekindPsi_prime_pow hℓ (by omega)]
    exact Nat.mul_ne_zero (pow_ne_zero _ hℓ.ne_zero) (by omega)
  have : Finite {H : AddSubgroup (Affine.baseChange W K).Point //
      IsAddCyclic H ∧ Nat.card H = ℓ ^ (m + 2)} :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact hψ)
  have : Finite {H : AddSubgroup (Affine.baseChange W K).Point // Nat.card H = ℓ ^ m} :=
    Nat.finite_of_card_ne_zero hm
  have : Finite {H : AddSubgroup (Affine.baseChange W K).Point //
      ¬IsAddCyclic H ∧ Nat.card H = ℓ ^ (m + 2)} :=
    Finite.of_equiv _ (notCyclicEquiv W hℓ hℓK m).symm
  rw [Nat.card_congr (cyclicSumEquiv W _), Nat.card_sum, hc,
    Nat.card_congr (notCyclicEquiv W hℓ hℓK m)]

/-- **Subgroups of prime-power order.** Let `W` be an elliptic curve over a field `F`, `K` an
algebraically closed field over `F` and `ℓ` a prime with `ℓ ≠ 0` in `K`. For every natural number
`m`, the number of subgroups of order `ℓ^m` of the group `W(K)` of `K`-points of `W` is
`ArithmeticFunction.sigma 1 (ℓ ^ m)`. -/
theorem natCard_addSubgroup_eq_sigma_one {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0) (m : ℕ) :
    Nat.card {H : AddSubgroup (Affine.baseChange W K).Point // Nat.card H = ℓ ^ m} =
      ArithmeticFunction.sigma 1 (ℓ ^ m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hℓ]
    match m, ih with
    | 0, _ =>
      rw [pow_zero, Finset.sum_range_one, pow_zero, Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun H H' => Subtype.ext ?_⟩, ⟨⟨⊥, AddSubgroup.card_bot⟩⟩⟩
      rw [AddSubgroup.eq_bot_of_card_eq H.1 H.2, AddSubgroup.eq_bot_of_card_eq H'.1 H'.2]
    | 1, _ =>
      have : Fact ℓ.Prime := ⟨hℓ⟩
      have hc := natCard_isAddCyclic_addSubgroup_eq_dedekindPsi (K := K) W hℓ hℓK (m := 1)
        one_pos
      have hiff : ∀ H : AddSubgroup (Affine.baseChange W K).Point,
          Nat.card H = ℓ ^ 1 ↔ IsAddCyclic H ∧ Nat.card H = ℓ ^ 1 := fun H =>
        ⟨fun h => ⟨isAddCyclic_of_prime_card (h.trans (pow_one ℓ)), h⟩, fun h => h.2⟩
      rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), hc,
        ArithmeticFunction.dedekindPsi_prime_pow hℓ one_pos, Finset.sum_range_succ,
        Finset.sum_range_one]
      ring
    | m + 2, ih =>
      have hm := ih m (by omega)
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hℓ] at hm
      rw [natCard_addSubgroup_prime_pow_add_two W hℓ hℓK m (by
        rw [hm]; exact (Finset.sum_pos (fun i _ => pow_pos hℓ.pos i) ⟨0, by simp⟩).ne'), hm,
        ArithmeticFunction.dedekindPsi_prime_pow hℓ (by omega),
        Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ _ (m + 1),
        show m + 2 - 1 = m + 1 by omega]
      ring

end WeierstrassCurve
