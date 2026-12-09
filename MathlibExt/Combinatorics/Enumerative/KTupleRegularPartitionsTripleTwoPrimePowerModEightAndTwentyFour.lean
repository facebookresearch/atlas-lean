/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitions
import Mathlib
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitionPrimePower
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.GaussThetaEulerProduct

/-!
# Congruences modulo 8 and 24 for triples of 2-regular partitions

For a prime congruent to 3, 5 or 7 modulo 8 and a natural number not divisible by that
prime, we prove the prime-power congruence modulo 8. Theta-product identities reduce it
to the exclusion of quadratic representations with odd prime valuation. When the natural
number is also not divisible by 3, the tuple-count congruence modulo 3 gives the conclusion
modulo 24.

## References

* Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
  and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Theorem 2,
  equations thm.p357mod8 and mod24.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology
namespace MetaMathlibExt

@[expose] public section

private theorem regular_euler :
    qEulerProduct 1 * lRegularPartitionSeries ℤ 2 = qEulerProduct 2 := by
  have hparts : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ (i + 1))
      (lRegularPartitionSeries ℤ 2) := by
    have heq : (mk fun n => ((Nat.Partition.restricted n (¬ 2 ∣ ·)).card : ℤ)) =
        lRegularPartitionSeries ℤ 2 := by
      ext n
      rw [coeff_mk, coeff_lRegularPartitionSeries]
      rfl
    rw [← heq]
    simpa only [Nat.Partition.card_restricted_eq_card_countRestricted _ (by decide : 0 < 2),
      Finset.sum_range_succ, Finset.sum_range_zero, mul_zero, mul_one, pow_zero, pow_one,
      zero_add] using (Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2)
        (by decide))
  have hprod := (WithPiTopology.hasProd_one_sub_X_pow ℤ).mul hparts
  rw [qEulerProduct_one, qEulerProduct]
  refine (hprod.congr_fun fun i => ?_).tprod_eq.symm
  rw [mul_comm 2 (i + 1), pow_mul]
  ring
private noncomputable def theta : ℤ⟦X⟧ :=
  boundedBilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m.natAbs)
private theorem euler_unit (k : ℕ) (hk : 1 ≤ k) : IsUnit (qEulerProduct k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct hk]
  exact isUnit_one
private theorem triple_series_mod_eight :
    map (Int.castRingHom (ZMod 8)) (lRegularPartitionSeries ℤ 2 ^ 3) =
      map (Int.castRingHom (ZMod 8)) (jacobiCubeSeries * theta) := by
  let φ := map (Int.castRingHom (ZMod 8))
  let A := φ (qEulerProduct 1)
  let B := φ (qEulerProduct 2)
  let R := φ (lRegularPartitionSeries ℤ 2)
  have hparts : A * R = B := by rw [← map_mul, regular_euler]
  have hcube : A ^ 3 * R ^ 3 = B ^ 3 := by rw [← mul_pow, hparts]
  have hpow : A ^ 8 = B ^ 4 := by
    ext n
    simp only [A, B, φ, ← map_pow, coeff_map, Int.coe_castRingHom]
    apply (ZMod.intCast_eq_intCast_iff _ _ 8).mpr
    simpa using qEulerProduct_iterated_primePower_congruence 2 3 1 1 1 Nat.prime_two
      (by decide) (by decide) (by decide) (by decide) n
  have htheta : B * φ theta = A ^ 2 := by
    rw [← map_mul]
    simpa only [theta, A, map_pow] using congrArg φ
      qEulerProduct_square_theta_identity.1.symm
  have hJ : φ jacobiCubeSeries = A ^ 3 := by
    dsimp only [A]
    rw [← map_pow, qEulerProduct_one, pentagonalSeries_pow_three]
  change φ _ = φ _
  rw [map_pow, map_mul, hJ]
  change R ^ 3 = A ^ 3 * φ theta
  apply (((euler_unit 1 (by decide)).map φ).pow 3 |>.mul
    ((euler_unit 2 (by decide)).map φ)).mul_left_cancel
  change (A ^ 3 * B) * R ^ 3 = (A ^ 3 * B) * (A ^ 3 * φ theta)
  calc
    _ = B * (A ^ 3 * R ^ 3) := by ring
    _ = B ^ 4 := by rw [hcube]; ring
    _ = A ^ 8 := hpow.symm
    _ = A ^ 6 * (B * φ theta) := by rw [htheta]; ring
    _ = _ := by ring
private theorem triangular_mul_theta : triangularThetaSeries * theta =
    rescale (-1 : ℤ) triangularThetaSeries * expand 2 two_ne_zero theta := by
  have htri : triangularThetaSeries * qEulerProduct 1 = qEulerProduct 2 ^ 2 := by
    simpa [qEulerProduct_one, qEulerProduct_eq_expand] using triangularThetaSeries_mul_pentagonal
  have htheta : qEulerProduct 2 * theta = qEulerProduct 1 ^ 2 :=
    qEulerProduct_square_theta_identity.1.symm
  have hexp : qEulerProduct 4 * expand 2 two_ne_zero theta = qEulerProduct 2 ^ 2 := by
    have h := congrArg (expand 2 two_ne_zero) htheta
    simpa [map_mul, map_pow, expand_qEulerProduct] using h
  have heven : rescale (-1 : ℤ) (qEulerProduct 2) = qEulerProduct 2 := by
    rw [qEulerProduct_eq_expand 2 two_ne_zero]
    ext n
    by_cases hn : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hn
      rw [coeff_rescale, coeff_expand_mul, pow_mul]
      simp
    · rw [coeff_rescale, coeff_expand_of_not_dvd _ _ _ hn, mul_zero]
  have hres : rescale (-1 : ℤ) triangularThetaSeries * rescale (-1) (qEulerProduct 1) =
      qEulerProduct 2 ^ 2 := by
    simpa only [map_mul, map_pow, heven] using congrArg (rescale (-1 : ℤ)) htri
  have hleft : qEulerProduct 1 * qEulerProduct 2 * (triangularThetaSeries * theta) =
      qEulerProduct 1 * qEulerProduct 2 * (qEulerProduct 1 * qEulerProduct 2) := by
    calc
      _ = (triangularThetaSeries * qEulerProduct 1) * (qEulerProduct 2 * theta) := by ring
      _ = _ := by rw [htri, htheta]; ring
  have hright : rescale (-1 : ℤ) triangularThetaSeries * expand 2 two_ne_zero theta =
      qEulerProduct 1 * qEulerProduct 2 := by
    apply (((euler_unit 1 (by decide)).map (rescale (-1 : ℤ))).mul
      (euler_unit 4 (by decide))).mul_left_cancel
    calc
      _ = (rescale (-1 : ℤ) triangularThetaSeries * rescale (-1) (qEulerProduct 1)) *
          (qEulerProduct 4 * expand 2 two_ne_zero theta) := by ring
      _ = qEulerProduct 2 ^ 4 := by rw [hres, hexp]; ring
      _ = (rescale (-1) (qEulerProduct 1) * qEulerProduct 1 * qEulerProduct 4) *
          qEulerProduct 2 := by rw [rescale_neg_one_qEulerProduct_identity]; ring
      _ = _ := by ring
  rw [hright]
  exact ((euler_unit 1 (by decide)).mul (euler_unit 2 (by decide))).mul_left_cancel hleft
private theorem jacobi_weight_mod_four (k : ℕ) :
    (4 : ℤ) ∣ (-1 : ℤ) ^ k * (2 * k + 1) - 1 := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow]
    obtain ⟨t, ht⟩ := h
    refine ⟨t, ?_⟩
    omega
  · rw [h.neg_one_pow]
    obtain ⟨t, ht⟩ := h
    refine ⟨-(t : ℤ) - 1, ?_⟩
    omega
private theorem coeff_triangle_at (k : ℕ) :
    coeff ((k + 1).choose 2) triangularThetaSeries = 1 := by
  rw [coeff_triangularThetaSeries, ite_eq_left]
  apply Finset.mem_image.mpr
  refine ⟨k, Finset.mem_range.mpr ?_, ?_⟩
  · have h := two_mul_choose_two_succ k
    nlinarith
  · simp [Nat.choose_two_right, Nat.mul_comm]
private theorem jacobi_sub_triangle_dvd_four :
    (4 : ℤ⟦X⟧) ∣ jacobiCubeSeries - triangularThetaSeries := by
  have hd (n : ℕ) : (4 : ℤ) ∣ coeff n (jacobiCubeSeries - triangularThetaSeries) := by
    by_cases hn : ∃ k : ℕ, (k + 1).choose 2 = n
    · obtain ⟨k, rfl⟩ := hn
      rw [map_sub, coeff_jacobiCubeSeries_triangle, coeff_triangle_at]
      exact jacobi_weight_mod_four k
    · have hJ := coeff_jacobiCubeSeries_eq_zero (not_exists.mp hn)
      have hT : coeff n triangularThetaSeries = 0 := by
        rw [coeff_triangularThetaSeries, ite_eq_right]
        intro hmem
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
        apply hn
        exact ⟨k, by simpa [Nat.choose_two_right, Nat.mul_comm] using hk⟩
      simp [hJ, hT]
  choose g hg using hd
  refine ⟨mk g, ?_⟩
  ext n
  simpa using hg n
private theorem coeff_jacobi_theta_mod_eight (n : ℕ)
    (hn : ∀ k : ℕ, (k + 1).choose 2 ≠ n) :
    Int.ModEq 8 (coeff n (jacobiCubeSeries * theta))
      (coeff n (triangularThetaSeries * theta)) := by
  obtain ⟨g, hg⟩ := jacobi_sub_triangle_dvd_four
  have hzero : coeff n (jacobiCubeSeries - triangularThetaSeries) = 0 := by
    rw [map_sub, coeff_jacobiCubeSeries_eq_zero hn]
    have hT : coeff n triangularThetaSeries = 0 := by
      rw [coeff_triangularThetaSeries, ite_eq_right]
      intro hmem
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
      exact hn k (by simpa [Nat.choose_two_right, Nat.mul_comm] using hk)
    simp [hT]
  let S := positiveUnilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m)
  have htheta : theta = 1 + 2 * S := qEulerProduct_square_theta_identity.2
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-coeff n (g * S), ?_⟩
  have heq : (jacobiCubeSeries - triangularThetaSeries) * theta =
      jacobiCubeSeries - triangularThetaSeries + 8 * (g * S) := by
    rw [htheta, hg]
    ring
  have hc := congrArg (coeff n) heq
  simp only [sub_mul, map_sub, map_add, hzero, zero_add, coeff_ofNat_mul] at hc
  linear_combination -hc
private theorem norm_dvd (p : ℕ) (hp : Nat.Prime p) (d x y : ℤ)
    (hd : ¬ IsSquare (-d : ZMod p)) (h : (p : ℤ) ∣ x ^ 2 + d * y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hz : (x : ZMod p) ^ 2 + (d : ZMod p) * (y : ZMod p) ^ 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    apply hd
    refine ⟨(x : ZMod p) / y, ?_⟩
    symm
    rw [← pow_two, div_pow, div_eq_iff (pow_ne_zero 2 hy)]
    linear_combination hz
  have hx : (x : ZMod p) = 0 := by
    simpa [hy] using hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy⟩
private theorem no_norm_odd (p : ℕ) (hp : Nat.Prime p) (d a : ℤ)
    (hd : ¬ IsSquare (-d : ZMod p)) (ha : ¬ (p : ℤ) ∣ a) (k : ℕ) :
    ∀ x y : ℤ, x ^ 2 + d * y ^ 2 ≠ (p : ℤ) ^ (2 * k + 1) * a := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  induction k with
  | zero =>
    intro x y h
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := norm_dvd p hp d x y hd (by rw [h]; simp)
    apply ha
    refine ⟨u ^ 2 + d * v ^ 2, ?_⟩
    apply mul_left_cancel₀ hp0
    rw [hu, hv] at h
    simp only [Nat.mul_zero, zero_add, pow_one] at h
    linear_combination -h
  | succ k ih =>
    intro x y h
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := norm_dvd p hp d x y hd (by
      rw [h]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    apply ih u v
    apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
    rw [hu, hv, show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, pow_add] at h
    linear_combination h
private theorem triangle_support (n : ℕ) (h : coeff n triangularThetaSeries ≠ 0) :
    ∃ k : ℕ, (k + 1).choose 2 = n := by
  by_contra! hn
  apply h
  rw [coeff_triangularThetaSeries, ite_eq_right]
  intro hmem
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
  exact hn k (by simpa [Nat.choose_two_right, Nat.mul_comm] using hk)
private theorem jacobi_support (n : ℕ) (h : coeff n jacobiCubeSeries ≠ 0) :
    ∃ k : ℕ, (k + 1).choose 2 = n := by
  by_contra! hn
  exact h (coeff_jacobiCubeSeries_eq_zero hn)
private theorem theta_support (n : ℕ) (h : coeff n theta ≠ 0) :
    ∃ m : ℤ, m ^ 2 = (n : ℤ) := by
  by_contra! hn
  apply h
  rw [theta, coeff_boundedBilateralSeries]
  exact Finset.sum_eq_zero fun m _ => by rw [ite_eq_right (hn m)]
private theorem expanded_theta_support (n : ℕ)
    (h : coeff n (expand 2 two_ne_zero theta) ≠ 0) :
    ∃ m : ℤ, 2 * m ^ 2 = (n : ℤ) := by
  by_cases hn : 2 ∣ n
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_expand_mul] at h
    obtain ⟨m, hm⟩ := theta_support k h
    exact ⟨m, by rw [hm]; push_cast; rfl⟩
  · exact (h (coeff_expand_of_not_dvd _ _ _ hn)).elim
private theorem rescaled_triangle_support (n : ℕ)
    (h : coeff n (rescale (-1 : ℤ) triangularThetaSeries) ≠ 0) :
    ∃ k : ℕ, (k + 1).choose 2 = n := by
  apply triangle_support n
  intro hn
  apply h
  rw [coeff_rescale, hn, mul_zero]
private theorem triangle_square_product_zero (f g : ℤ⟦X⟧) (c : ℤ) (n : ℕ)
    (hf : ∀ i, coeff i f ≠ 0 → ∃ k : ℕ, (k + 1).choose 2 = i)
    (hg : ∀ j, coeff j g ≠ 0 → ∃ m : ℤ, c * m ^ 2 = (j : ℤ))
    (hn : ∀ k : ℕ, ∀ m : ℤ, (2 * (k : ℤ) + 1) ^ 2 + 8 * c * m ^ 2 ≠ 8 * (n : ℤ) + 1) :
    coeff n (f * g) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  by_cases hi : coeff ij.1 f = 0
  · simp [hi]
  by_cases hj : coeff ij.2 g = 0
  · simp [hj]
  obtain ⟨k, hk⟩ := hf ij.1 hi
  obtain ⟨m, hm⟩ := hg ij.2 hj
  have hsum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have htri : 2 * (ij.1 : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    rw [← hk]
    exact_mod_cast two_mul_choose_two_succ k
  exfalso
  apply hn k m
  have hsum' : (ij.1 : ℤ) + ij.2 = n := by exact_mod_cast hsum
  nlinarith only [htri, hm, hsum']
private theorem prime_index_eight (p n α : ℕ) (hp : Nat.Prime p)
    (hres : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) :
    8 * (p ^ (2 * α + 1) * n + (p ^ (2 * α + 2) - 1) / 8) + 1 =
      p ^ (2 * α + 1) * (8 * n + p) := by
  have hsq : p ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases hres with h | h | h <;> simp [h]
  have hpow : p ^ (2 * α + 2) % 8 = 1 := by
    rw [show 2 * α + 2 = 2 * (α + 1) by omega, pow_mul, Nat.pow_mod, hsq]
    simp
  have hd : 8 ∣ p ^ (2 * α + 2) - 1 := by omega
  have hquot := Nat.mul_div_cancel' hd
  have hpos := pow_pos hp.pos (2 * α + 2)
  have hsucc : p ^ (2 * α + 2) = p ^ (2 * α + 1) * p := by
    rw [show 2 * α + 2 = (2 * α + 1) + 1 by omega, pow_succ]
  calc
    _ = 8 * (p ^ (2 * α + 1) * n) + p ^ (2 * α + 2) := by omega
    _ = _ := by rw [hsucc]; ring
private theorem prime_not_dvd_base (p n : ℕ) (hp : Nat.Prime p)
    (hres : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) (hpn : ¬ p ∣ n) :
    ¬ (p : ℤ) ∣ (8 * (n : ℤ) + p) := by
  have hp8 : ¬ p ∣ 8 := by
    intro h
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using h : p ∣ 2 ^ 3)
    have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  intro h
  have hb : p ∣ 8 * n + p := by exact_mod_cast h
  have h8n : p ∣ 8 * n := (Nat.dvd_add_iff_left (dvd_refl p)).mpr hb
  exact hpn ((hp.dvd_mul.mp h8n).resolve_left hp8)
private theorem index_not_dvd_three (p n α i : ℕ)
    (hi : 8 * i + 1 = p ^ (2 * α + 1) * (8 * n + p)) (hn : ¬ 3 ∣ n) : ¬ 3 ∣ i := by
  intro h
  have hi0 : i % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  have hn3 : n % 3 = 1 ∨ n % 3 = 2 := by
    have hnot : n % 3 ≠ 0 := fun hzero => hn (Nat.dvd_of_mod_eq_zero hzero)
    omega
  have hmod := congrArg (fun a : ℕ => a % 3) hi
  have hp3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hodd : p ^ (2 * α + 1) % 3 = p % 3 := by
    rcases hp3 with h0 | h1 | h2
    · simp [Nat.pow_mod, h0]
    · simp [Nat.pow_mod, h1]
    · simp [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h2]
  rcases hp3 with hp3 | hp3 | hp3 <;> rcases hn3 with hn3 | hn3 <;>
    simp [Nat.add_mod, Nat.mul_mod, hi0, hodd, hp3, hn3] at hmod
/--
**Congruences modulo 8 and 24 for triples of 2-regular partitions.** Let $T_2(n)$ be the
number of triples of $2$-regular partitions (partitions with no even part) whose sizes add up to
$n$. Let $p$ be a prime with $p \equiv 3$, $5$ or $7 \pmod 8$, and let $n$ and $\alpha$ be
natural numbers with $p \nmid n$. Then
$$T_2\left(p^{2\alpha+1} n + \frac{p^{2\alpha+2}-1}{8}\right) \equiv 0 \pmod 8,$$
and if moreover $3 \nmid n$, this value is also $\equiv 0 \pmod{24}$.

The division by $8$ is exact because $p$ is odd.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Theorem 2, equations
thm.p357mod8 and mod24.
-/
public theorem tripleTwo_primePower_mod_eight_and_twentyFour (p n α : ℕ)
    (hp : Nat.Prime p) (hres : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) (hpn : ¬ p ∣ n) :
    let index := p ^ (2 * α + 1) * n + (p ^ (2 * α + 2) - 1) / 8
    Nat.ModEq 8 (tripleRegularPartitionCount 2 index) 0 ∧
      (¬ 3 ∣ n → Nat.ModEq 24 (tripleRegularPartitionCount 2 index) 0)
    := by
  let i := p ^ (2 * α + 1) * n + (p ^ (2 * α + 2) - 1) / 8
  have hi : 8 * i + 1 = p ^ (2 * α + 1) * (8 * n + p) :=
    prime_index_eight p n α hp hres
  have hiZ : 8 * (i : ℤ) + 1 = (p : ℤ) ^ (2 * α + 1) * (8 * (n : ℤ) + p) := by
    exact_mod_cast hi
  have hbase := prime_not_dvd_base p n hp hres hpn
  have h8 : Nat.ModEq 8 (tripleRegularPartitionCount 2 i) 0 := by
    let : Fact (Nat.Prime p) := ⟨hp⟩
    have hc : Int.ModEq 8 (coeff i (jacobiCubeSeries * theta)) 0 := by
      rcases hres with h3 | h57
      · have hd : ¬ IsSquare (-1 : ZMod p) := by
          intro hs
          have hm := ZMod.exists_sq_eq_neg_one_iff.mp hs
          omega
        have hno (x y : ℤ) : x ^ 2 + y ^ 2 ≠ 8 * (i : ℤ) + 1 := by
          simpa only [one_mul, hiZ] using no_norm_odd p hp 1 (8 * (n : ℤ) + p)
            (by simpa using hd) hbase α x y
        have hntri (k : ℕ) : (k + 1).choose 2 ≠ i := by
          intro hk
          have ht : 2 * (i : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
            rw [← hk]
            exact_mod_cast two_mul_choose_two_succ k
          apply hno (2 * k + 1) 0
          nlinarith only [ht]
        have hz : coeff i (rescale (-1 : ℤ) triangularThetaSeries *
            expand 2 two_ne_zero theta) = 0 := by
          apply triangle_square_product_zero _ _ 2 i rescaled_triangle_support
            expanded_theta_support
          intro k m
          convert hno (2 * k + 1) (4 * m) using 1
          ring
        have hcong := coeff_jacobi_theta_mod_eight i hntri
        rwa [triangular_mul_theta, hz] at hcong
      · have hd : ¬ IsSquare (-2 : ZMod p) := by
          intro hs
          have hm := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mp hs
          rcases h57 with h5 | h7 <;> omega
        have hno (x y : ℤ) : x ^ 2 + 2 * y ^ 2 ≠ 8 * (i : ℤ) + 1 := by
          simpa only [hiZ] using
            no_norm_odd p hp 2 (8 * (n : ℤ) + p) (by simpa using hd) hbase α x y
        have hz : coeff i (jacobiCubeSeries * theta) = 0 := by
          apply triangle_square_product_zero _ _ 1 i jacobi_support
            (fun j hj => by simpa only [one_mul] using theta_support j hj)
          intro k m
          convert hno (2 * k + 1) (2 * m) using 1
          ring
        rw [hz]
    have hcoeff := congrArg (coeff i) triple_series_mod_eight
    simp only [coeff_map, Int.coe_castRingHom, coeff_lRegularPartitionSeries_pow] at hcoeff
    change (tripleRegularPartitionCount 2 i : ZMod 8) =
      (coeff (R := ℤ) i (jacobiCubeSeries * theta) : ZMod 8) at hcoeff
    have hz : (tripleRegularPartitionCount 2 i : ZMod 8) = 0 := by
      rw [hcoeff]
      simpa using (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hc
    apply Nat.modEq_zero_iff_dvd.mpr
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  refine ⟨h8, ?_⟩
  intro hn3
  have hi3 := index_not_dvd_three p n α i hi hn3
  have hr : i % 3 = 1 ∨ i % 3 = 2 := by
    have hnot : i % 3 ≠ 0 := fun hzero => hi3 (Nat.dvd_of_mod_eq_zero hzero)
    omega
  have h3 : Nat.ModEq 3 (tripleRegularPartitionCount 2 i) 0 := by
    rcases hr with h1 | h2
    · have he : 3 * (i / 3) + 1 = i := by omega
      rw [tripleRegularPartitionCount, ← he]
      simpa using kTupleRegularPartition_primePower_congruent 3 1 2 1 1 1 (i / 3)
        Nat.prime_three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · have he : 3 * (i / 3) + 2 = i := by omega
      rw [tripleRegularPartitionCount, ← he]
      simpa using kTupleRegularPartition_primePower_congruent 3 1 2 1 1 2 (i / 3)
        Nat.prime_three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 3)).mp ⟨h8, h3⟩

end

end MetaMathlibExt
