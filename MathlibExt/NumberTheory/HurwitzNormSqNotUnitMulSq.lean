/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeCardHurwitzNormEq

/-!
# Hurwitz quaternions of square norm that are not unit multiples of squares

For a scalar unit multiple of a square, the doubled real parts of the unit and the root
restrict the norm of the root to a sum of three squares. For a large odd divisor, a comparison
of the norm fibers instead produces a witness without prescribing its real part.
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
/-- The Hurwitz order: quaternions with all coordinates in `ℤ` or all in `ℤ + 1/2`. -/
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)

set_option quotPrecheck false in
/-- `Q = U R²` for a unit `U ∈ Q_Hur` and some `R ∈ Q_Hur` of norm `r`. -/
local notation "IsUnitMulSq" Q:max r:max => ∃ U ∈ 𝐇, Quaternion.normSq U = 1 ∧
  ∃ R ∈ 𝐇, Quaternion.normSq R = ((r : ℕ) : ℚ) ∧ Q = U * R ^ 2

private theorem integral_trace {q : Quaternion ℚ} (hq : q ∈ 𝐇) :
    ∃ t : ℤ, 2 * q.re = (t : ℚ) := by
  rcases hq with ⟨a, _, _, _, ha, _⟩ | ⟨a, _, _, _, ha, _⟩
  · exact ⟨2 * a, by simp [ha]⟩
  · exact ⟨2 * a + 1, by push_cast; rw [ha]; ring⟩

private theorem three_squares_of_zero_re {q : Quaternion ℚ} {r : ℕ} (hq : q ∈ 𝐇)
    (hn : Quaternion.normSq q = (r : ℚ)) (hz : q.re = 0) :
    ∃ a b c : ℕ, r = a ^ 2 + b ^ 2 + c ^ 2 := by
  rcases hq with ⟨_, b, c, d, _, hb, hc, hd⟩ | ⟨a, _, _, _, ha, _⟩
  · have hs : (r : ℤ) = b ^ 2 + c ^ 2 + d ^ 2 := by
      exact_mod_cast (show (r : ℚ) = (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 by
        simpa [Quaternion.normSq_def', hz, hb, hc, hd] using hn.symm)
    refine ⟨b.natAbs, c.natAbs, d.natAbs, ?_⟩
    exact_mod_cast (show (r : ℤ) = (b.natAbs : ℤ) ^ 2 + (c.natAbs : ℤ) ^ 2 + (d.natAbs : ℤ) ^ 2 by
      simpa only [Int.natCast_natAbs, sq_abs] using hs)
  · have himpossible : (2 * a + 1 : ℤ) = 0 := by
      exact_mod_cast (show 2 * (a : ℚ) + 1 = 0 by rw [ha] at hz; linarith)
    omega

-- A square equal to j times r gives one, two, or three equal squares when 1 ≤ j ≤ 4.
private theorem three_squares_of_small_multiplier {r t j : ℕ} (hpos : 0 < j) (hle : j ≤ 4)
    (ht : t ^ 2 = r * j) : ∃ a b c : ℕ, r = a ^ 2 + b ^ 2 + c ^ 2 := by
  have divide (p : ℕ) (hp : p.Prime) (hd : p ∣ j) : p ∣ t := by
    have hs : p ∣ t ^ 2 := by rw [ht]; exact dvd_mul_of_dvd_right hd r
    exact hp.dvd_of_dvd_pow hs
  have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hj with rfl | rfl | rfl | rfl
  · exact ⟨t, 0, 0, by simpa using ht.symm⟩
  · obtain ⟨a, ha⟩ := divide 2 Nat.prime_two (by decide)
    exact ⟨a, a, 0, by rw [ha] at ht; nlinarith only [ht]⟩
  · obtain ⟨a, ha⟩ := divide 3 Nat.prime_three (by decide)
    exact ⟨a, a, a, by rw [ha] at ht; nlinarith only [ht]⟩
  · obtain ⟨a, ha⟩ := divide 2 Nat.prime_two (by decide)
    exact ⟨a, 0, 0, by rw [ha] at ht; nlinarith only [ht]⟩

private theorem three_squares_of_scalar {r : ℕ}
    (h : ∃ U ∈ 𝐇, Quaternion.normSq U = 1 ∧ ∃ R ∈ 𝐇,
      Quaternion.normSq R = (r : ℚ) ∧ (r : Quaternion ℚ) = U * R ^ 2) :
    ∃ a b c : ℕ, r = a ^ 2 + b ^ 2 + c ^ 2 := by
  obtain ⟨U, hU, hUn, R, hR, hRn, heq⟩ := h
  have hs : R ^ 2 = star U * (r : Quaternion ℚ) := by
    calc
      R ^ 2 = (star U * U) * R ^ 2 := by simp [Quaternion.star_mul_self, hUn]
      _ = star U * (U * R ^ 2) := mul_assoc _ _ _
      _ = star U * (r : Quaternion ℚ) := congrArg (star U * ·) heq.symm
  have hreal := congrArg (fun q : Quaternion ℚ => q.re) hs
  simp only [pow_two, Quaternion.re_mul, Quaternion.re_star, Quaternion.re_natCast,
    Quaternion.imI_natCast, Quaternion.imJ_natCast, Quaternion.imK_natCast,
    mul_zero, sub_zero] at hreal
  obtain ⟨k, hk⟩ := integral_trace hU
  obtain ⟨t, ht⟩ := integral_trace hR
  have hbound : k ^ 2 ≤ 4 := by
    exact_mod_cast (show (k : ℚ) ^ 2 ≤ 4 by
      rw [← hk]
      rw [Quaternion.normSq_def'] at hUn
      nlinarith only [hUn, sq_nonneg U.imI, sq_nonneg U.imJ, sq_nonneg U.imK])
  have hklo : -2 ≤ k := by nlinarith only [hbound, sq_nonneg (k + 2)]
  have hkhi : k ≤ 2 := by nlinarith only [hbound, sq_nonneg (k - 2)]
  have hid : t ^ 2 = (r : ℤ) * (k + 2) := by
    exact_mod_cast (show (t : ℚ) ^ 2 = (r : ℚ) * ((k : ℚ) + 2) by
      rw [← ht, ← hk]
      rw [Quaternion.normSq_def'] at hRn
      nlinarith only [hreal, hRn])
  let j := (k + 2).toNat
  have hj : (j : ℤ) = k + 2 := Int.toNat_of_nonneg (by omega)
  have htj : t.natAbs ^ 2 = r * j := by
    exact_mod_cast (show (t.natAbs : ℤ) ^ 2 = (r : ℤ) * (j : ℤ) by
      rwa [Int.natCast_natAbs, sq_abs, hj])
  by_cases hz : j = 0
  · have ht0 : t ^ 2 = 0 := by simpa [← hj, hz] using hid
    have hzero : t = 0 := by simpa using ht0
    apply three_squares_of_zero_re hR hRn
    rw [hzero, Int.cast_zero] at ht
    linarith
  · exact three_squares_of_small_multiplier (by omega) (by omega) htj

private def oddDivisors (n : ℕ) : Finset ℕ := n.divisors.filter Odd

private theorem odd_divisor_sum_pos {n : ℕ} (hn : 0 < n) : 0 < ∑ d ∈ oddDivisors n, d := by
  have h1 : 1 ∈ oddDivisors n := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩, by decide⟩
  exact Finset.single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) h1

private theorem odd_divisor_sum_growth {r m : ℕ} (hr : 0 < r) (ho : Odd m) (hm : 24 < m)
    (hd : m ∣ r) : 24 * (∑ d ∈ oddDivisors r, d) < ∑ d ∈ oddDivisors (r ^ 2), d := by
  have hsub : (oddDivisors r).image (m * ·) ⊆ oddDivisors (r ^ 2) := by
    intro x hx
    obtain ⟨d, hd', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdvd, hodd⟩ := Finset.mem_filter.mp hd'
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, pow_ne_zero _ hr.ne'⟩, ho.mul hodd⟩
    simpa only [pow_two] using mul_dvd_mul hd (Nat.mem_divisors.mp hdvd).1
  calc
    24 * (∑ d ∈ oddDivisors r, d) < m * (∑ d ∈ oddDivisors r, d) :=
      Nat.mul_lt_mul_of_pos_right hm (odd_divisor_sum_pos hr)
    _ = ∑ e ∈ (oddDivisors r).image (m * ·), e := by
      rw [Finset.mul_sum, Finset.sum_image (by
        intro x _ y _ hxy
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hxy)]
    _ ≤ ∑ e ∈ oddDivisors (r ^ 2), e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => Nat.zero_le d)

private theorem exists_of_large_odd_divisor {r m : ℕ} (hr : 0 < r) (ho : Odd m)
    (hm : 24 < m) (hd : m ∣ r) :
    ∃ Q ∈ 𝐇, Quaternion.normSq Q = ((r ^ 2 : ℕ) : ℚ) ∧ ¬ IsUnitMulSq Q r := by
  classical
  let F (n : ℕ) := Set.ofPred fun q : Quaternion ℚ => q ∈ 𝐇 ∧ Quaternion.normSq q = (n : ℚ)
  have cardF (n : ℕ) (hn : 0 < n) : (F n).ncard = 24 * ∑ d ∈ oddDivisors n, d :=
    card_hurwitz_norm_eq n hn
  have finF (n : ℕ) (hn : 0 < n) : (F n).Finite := by
    apply Set.finite_of_ncard_ne_zero
    rw [cardF n hn]
    exact Nat.ne_of_gt (Nat.mul_pos (by decide) (odd_divisor_sum_pos hn))
  have hunit : (F 1).ncard = 24 := by
    rw [cardF 1 (by decide)]
    decide
  let f (p : Quaternion ℚ × Quaternion ℚ) := p.1 * p.2 ^ 2
  let pairs := F 1 ×ˢ F r
  have hfin : pairs.Finite := (finF 1 (by decide)).prod (finF r hr)
  by_contra h
  have hsub : F (r ^ 2) ⊆ f '' pairs := by
    intro q hq
    have hu : IsUnitMulSq q r := by
      by_contra hn
      exact h ⟨q, hq.1, hq.2, hn⟩
    obtain ⟨u, hu, hun, v, hv, hvn, he⟩ := hu
    exact ⟨(u, v), ⟨⟨hu, hun⟩, ⟨hv, hvn⟩⟩, he.symm⟩
  have hle : (F (r ^ 2)).ncard ≤ (F 1).ncard * (F r).ncard := calc
    (F (r ^ 2)).ncard ≤ (f '' pairs).ncard := Set.ncard_le_ncard hsub (hfin.image f)
    _ ≤ pairs.ncard := Set.ncard_image_le hfin
    _ = (F 1).ncard * (F r).ncard := by change (F 1 ×ˢ F r).ncard = _; rw [Set.ncard_prod]
  rw [hunit, cardF _ hr, cardF _ (pow_pos hr 2)] at hle
  exact (Nat.not_lt_of_ge hle) (Nat.mul_lt_mul_of_pos_left
    (odd_divisor_sum_growth hr ho hm hd) (by decide))

/-- **Hurwitz quaternions of square norm that are not a unit times a square.** A Hurwitz
quaternion is a quaternion whose four rational coordinates are either all integers or all halves
of odd integers; its norm is the sum of the squares of its coordinates, and a Hurwitz unit is a
Hurwitz quaternion of norm $1$. Let $r$ be a positive integer that is not a sum of three squares
of integers, or that is divisible by an odd integer greater than $24$. Then some Hurwitz
quaternion $Q$ of norm $r^2$ cannot be written as $Q = UR^2$ with $U$ a Hurwitz unit and $R$ a
Hurwitz quaternion of norm $r$. If $r$ is not a sum of three squares of integers, then $Q = r$,
viewed as a quaternion with zero imaginary part, is such a quaternion.

Source: Asada, Fang, Fourakis, Manski, McNew, Miller, Moreland, Yamin, and Zhang, *Avoiding
3-Term Geometric Progressions in Hurwitz Quaternions*, J. Integer Seq. 27 (2024), Article
24.7.7, Proposition 20. -/
public theorem exists_hurwitz_norm_sq_not_unit_mul_sq (r : ℕ) (hr : 0 < r)
    (h : (¬ ∃ a b c : ℕ, r = a ^ 2 + b ^ 2 + c ^ 2) ∨ ∃ m : ℕ, Odd m ∧ 24 < m ∧ m ∣ r) :
    (∃ Q ∈ 𝐇, Quaternion.normSq Q = ((r ^ 2 : ℕ) : ℚ) ∧ ¬ IsUnitMulSq Q r) ∧
      ((¬ ∃ a b c : ℕ, r = a ^ 2 + b ^ 2 + c ^ 2) →
        ¬ IsUnitMulSq ((r : ℚ) : Quaternion ℚ) r) := by
  refine ⟨?_, fun hn hq => hn (three_squares_of_scalar hq)⟩
  rcases h with hn | ⟨m, ho, hm, hd⟩
  · refine ⟨((r : ℚ) : Quaternion ℚ), Or.inl ⟨r, 0, 0, 0, rfl, rfl, rfl, rfl⟩, ?_,
      fun hq => hn (three_squares_of_scalar hq)⟩
    rw [Nat.cast_pow]
    exact Quaternion.normSq_coe (x := (r : ℚ))
  · exact exists_of_large_odd_divisor hr ho hm hd

end MetaMathlibExt
