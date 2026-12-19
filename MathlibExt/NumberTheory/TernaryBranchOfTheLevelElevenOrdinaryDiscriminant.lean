/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.SquareClasses
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib

/-! # A ternary discriminant and its simple zero -/

namespace MetaMathlibExt

open Finset

private local instance hidaPrime : Fact (Nat.Prime 3) :=
  ⟨by decide⟩

private abbrev O :=
  ℤ_[3]

private def ball :=
  { x : O // (3 : O) ∣ x }

private theorem n3 : ‖(3 : O)‖ = 1 / 3 := by
  simpa only [Nat.cast_ofNat, one_div] using (@PadicInt.norm_p 3 _)

private theorem sm (g : ℕ → O) : Summable fun n ↦ (3 : O) ^ n * g n := by
  apply
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 3 : ℝ))
        (by norm_num)).of_norm_bounded
  intro n; rw [norm_mul, norm_pow, n3];
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

private noncomputable def tailD (c : ℕ → O) (x : O) : O :=
  ∑' n : ℕ, (3 : O) ^ n * (c (n + 2) * x ^ (n + 2))

private theorem diffD (c : ℕ → O) (x y : O) : x - y ∣ tailD c x - tailD c y := by
  let g (n : ℕ) := c (n + 2) * ∑ i ∈ range (n + 2), x ^ i * y ^ (n + 2 - 1 - i)
  use ∑' n : ℕ, (3 : O) ^ n * g n
  unfold tailD; rw [← (sm _).tsum_sub (sm _), ← (sm g).tsum_mul_left]; apply tsum_congr;
  intro n
  dsimp only [g]; have H := geom_sum₂_mul x y (n + 2)
  simp only [Nat.add_succ_sub_one] at H ⊢
  linear_combination (3 : O) ^ n * c (n + 2) * H.symm

private noncomputable def ev (c : ℕ → O) (w : O) : O :=
  ∑' n : ℕ, c n * w ^ n

private theorem scale (c : ℕ → O) (x : O) :
    ev c (3 * x) = c 0 + 3 * c 1 * x + 9 * tailD c x := by
  have ss : Summable fun n : ℕ ↦ c n * (3 * x) ^ n := by
    convert sm (fun n ↦ c n * x ^ n) using 1; funext n; rw [mul_pow]; ring
  rw [ev, ← ss.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_succ];
  simp only [sum_range_zero, zero_add, pow_zero, mul_one, pow_one]; unfold tailD
  rw [← (sm _).tsum_mul_left]; congr 1
  · ring
  · apply tsum_congr; intro n; rw [mul_pow, pow_add (3 : O)]; ring

private theorem residue (x : O) : IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]

private theorem iff3 (x : O) : (3 : O) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton];
  rfl

private theorem coeffs (c : ℕ → O) (h4 : PadicInt.toZModPow 2 (ev c (4 ^ 4 - 1)) = 3)
    (h6 : PadicInt.toZModPow 2 (ev c (4 ^ 6 - 1)) = 6) :
    PadicInt.toZModPow 2 (c 0) = 6 ∧ PadicInt.toZMod (c 1) = 2 := by
  rw [show (4 ^ 4 - 1 : O) = 3 * 85 by norm_num, scale] at h4
  rw [show (4 ^ 6 - 1 : O) = 3 * 1365 by norm_num, scale] at h6
  simp only [map_add, map_mul, map_ofNat] at h4 h6
  let b := PadicInt.toZModPow 2 (c 1); let a := PadicInt.toZModPow 2 (c 0)
  have C :
    ∀ a b x y : ZMod (3 ^ 2),
      a + 3 * b * 85 + 9 * x = 3 →
        a + 3 * b * 1365 + 9 * y = 6 →
          a = 6 ∧ (ZMod.castHom (show 3 ∣ 3 ^ 2 by decide) (ZMod 3)) b = 2 :=
    by decide +kernel
  obtain ⟨A, B⟩ := C a b _ _ h4 h6
  refine ⟨A, ?_⟩
  have hh := PadicInt.cast_toZModPow (p := 3) 1 2 (by decide) (c 1)
  change ZMod.cast b = 2 at B
  have eq : PadicInt.toZModPow (p := 3) 1 (c 1) = PadicInt.toZMod (c 1) := by
    have H :
      (ZMod.castHom (show 3 ^ 1 ∣ 3 by decide) (ZMod 3)).comp (PadicInt.toZModPow 1) =
        PadicInt.toZMod := by
      apply ZMod.ringHom_eq_of_ker_eq; ext z
      simp only [pow_one,ZMod.castHom_self,RingHomCompTriple.comp_eq,RingHom.mem_ker]
      rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,pow_one,←RingHom.mem_ker,
        PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p]
    simpa using DFunLike.congr_fun H (c 1)
  simpa [← eq, ← hh] using B

private theorem divided (c : ℕ → O) (b : PadicInt.toZMod (c 1) = 2) (x y : O) :
    ∃ u : Oˣ,
      PadicInt.toZMod (u : O) = 2 ∧ ev c (3 * x) - ev c (3 * y) = (3 * x - 3 * y) * (u : O) := by
  obtain ⟨d, hd⟩ := diffD c x y
  have r : PadicInt.toZMod (c 1 + 3 * d) = 2 := by
    rw [map_add, map_mul, map_ofNat, b, show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero]
  have h := (residue _).mpr (r ▸ (by decide : (2 : ZMod 3) ≠ 0))
  refine ⟨h.unit, by simpa only [h.unit_spec] using r, ?_⟩
  rw [h.unit_spec, scale, scale]; linear_combination 9 * hd

private theorem sur (c : ℕ → O) (a : 3 ∣ c 0) (b : PadicInt.toZMod (c 1) = 2) (y : O) :
    ∃ x : O, ev c (3 * x) = 3 * y := by
  obtain ⟨a, ha⟩ := a
  have hb := (residue _).mpr (b ▸ (by decide : (2 : ZMod 3) ≠ 0)); let U := hb.unit
  let F (x : O) := (↑(U⁻¹) : O) * (y - a - 3 * tailD c x)
  have contr : ContractingWith (1 / 3 : NNReal) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x z; rw [dist_eq_norm, dist_eq_norm]; obtain ⟨d, hd⟩ := diffD c x z
    have eq : F x - F z = -(↑(U⁻¹) : O) * 3 * ((x - z) * d) := by
      dsimp [F]
      linear_combination -(↑(U⁻¹) : O) * 3 * hd
    rw [eq, norm_mul, norm_mul, norm_mul, norm_neg, PadicInt.norm_units, n3, one_mul];
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat];
    nlinarith [PadicInt.norm_le_one d, norm_nonneg (x - z)]
  let x := contr.fixedPoint F
  have H : F x = x := contr.fixedPoint_isFixedPt
  have T := congrArg (fun v : O ↦ (U : O) * v) H
  change (U : O) * ((↑(U⁻¹) : O) * (y - a - 3 * tailD c x)) = (U : O) * x at T
  rw [← mul_assoc, Units.mul_inv, one_mul] at T; change _ = hb.unit * x at T;
  rw [hb.unit_spec] at T
  refine ⟨x, ?_⟩; rw [scale, ha]; linear_combination -3 * T

private theorem compat (x : O) :
    (ZMod.castHom (show 3 ∣ 3 ^ 2 by decide) (ZMod 3)) (PadicInt.toZModPow 2 x) =
      PadicInt.toZMod x := by
  have M :
    (ZMod.castHom (show 3 ∣ 3 ^ 2 by decide) (ZMod 3)).comp (PadicInt.toZModPow 2) =
      PadicInt.toZMod := by
    apply ZMod.ringHom_eq_of_ker_eq
    ext a; change ZMod.cast (PadicInt.toZModPow 2 a) = 0 ↔ PadicInt.toZMod a = 0
    have eq := PadicInt.cast_toZModPow (p := 3) 1 2 (by decide) a
    change ((PadicInt.toZModPow 2 a).cast : ZMod (3 ^ 1)) = 0 ↔ _
    rw [eq, ← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, ← RingHom.mem_ker,
      PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
  exact DFunLike.congr_fun M x

private theorem quotient (c : ℕ → O) (b : PadicInt.toZMod (c 1) = 2) (a : O)
    (ha : c 0 = 3 * a) (s : ℕ) :
    ∃ e : Equiv.Perm (ZMod (3 ^ s)),
      ∀ x y : O, ev c (3 * x) = 3 * y → e (PadicInt.toZModPow s x) = PadicInt.toZModPow s y := by
  classical
  let T (x : O) := a + c 1 * x + 3 * tailD c x
  have hT (x : O) : ev c (3 * x) = 3 * T x := by rw [scale, ha]; dsimp [T]; ring
  let proj := PadicInt.toZModPow (p := 3) s
  have equiv (x y : O) : proj (T x) = proj (T y) ↔ proj x = proj y := by
    obtain ⟨u, _, eq⟩ := divided c b x y
    rw [hT, hT] at eq
    have E : T x - T y = (x - y) * (u : O) := by
      apply mul_left_cancel₀ (by norm_num : (3 : O) ≠ 0); linear_combination eq
    have U := u.isUnit.map proj
    rw [← sub_eq_zero, ← map_sub, E, map_mul, map_sub, IsUnit.mul_left_eq_zero U, sub_eq_zero]
  let lift (z : ZMod (3 ^ s)) : O := z.val
  have sectionP (z : ZMod (3 ^ s)) : proj (lift z) = z := by simp [proj, lift]
  let f (z : ZMod (3 ^ s)) := proj (T (lift z))
  have inj : Function.Injective f := fun x y e ↦
    (sectionP x).symm.trans (((equiv _ _).mp e).trans (sectionP y))
  refine ⟨Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩, ?_⟩
  intro x y eq; rw [hT] at eq;
  obtain rfl : T x = y := mul_left_cancel₀ (by norm_num : (3 : O) ≠ 0) eq
  exact (equiv _ _).mpr (sectionP _)

open Classical in
/-- **The ternary branch of the level-eleven ordinary discriminant**

Let $D(w)=\sum c_nw^n$ with $c_n\in\mathbb Z_3$. The ordinary Hecke computations at
weights four and six give $D(4^4-1)=3$ and $D(4^6-1)=6$ modulo nine. Then $c_0=6$ modulo nine
and $c_1=2$ modulo three. On $3\mathbb Z_3$ the series defines a bijective isometry and
permutes every finite quotient of this ball. Its unique zero satisfies $r=6$ modulo nine.
For $w-r=3^ku\ne0$ with $u$ a unit, $D(w)$ is a square precisely when $k$ is even and
$u=2$ modulo three. The quadratic splitting test uses these two specialization congruences,
not an assumption about the full ordinary Hecke algebra.

Source: Kevin Buzzard, [Examples of Hida families](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/examples_of_hida_families.pdf#page=2),
§2, example 4, p. 2. The finite permutations, isometry and square test are consequences
of the two discriminant computations. -/
public theorem ternary_branch_of_the_level_eleven_ordinary_discriminant
    (D : PowerSeries ℤ_[3]) :
    let c (n : ℕ) := PowerSeries.coeff n D
    let f (x : ℤ_[3]) := ∑' n : ℕ, c n * x ^ n
    PadicInt.toZModPow 2 (f (4 ^ 4 - 1)) = 3 →
      PadicInt.toZModPow 2 (f (4 ^ 6 - 1)) = 6 →
        PadicInt.toZModPow 2 (c 0) = 6 ∧
          PadicInt.toZMod (c 1) = 2 ∧
            (∀ x : ℤ_[3], 3 ∣ x → 3 ∣ f x) ∧
            (∀ x y : ℤ_[3], 3 ∣ x → 3 ∣ y → ‖f x - f y‖ = ‖x - y‖) ∧
              (∀ y : ℤ_[3], 3 ∣ y → ∃ x : ℤ_[3], 3 ∣ x ∧ f x = y) ∧
                (∀ s : ℕ,
                    ∃ e : Equiv.Perm (ZMod (3 ^ s)),
                      ∀ x y : ℤ_[3],
                        f (3 * x) = 3 * y →
                          e (PadicInt.toZModPow s x) = PadicInt.toZModPow s y) ∧
                  ∃ r : ℤ_[3],
                    3 ∣ r ∧
                      PadicInt.toZModPow 2 r = 6 ∧
                        f r = 0 ∧
                          (∀ x : ℤ_[3], 3 ∣ x → f x = 0 → x = r) ∧
                            ∀ x : ℤ_[3],
                              3 ∣ x →
                                ∀ (k : ℕ) (u : ℤ_[3]ˣ),
                                  x - r = 3 ^ k * (u : ℤ_[3]) →
                                    (IsSquare (f x : ℚ_[3]) ↔
                                      Even k ∧ PadicInt.toZMod (u : ℤ_[3]) = 2) := by
  intro c f h4 h6
  obtain ⟨A, B⟩ := coeffs c h4 h6
  have a : 3 ∣ c 0 := (iff3 _).mpr (by rw [← compat, A]; decide +kernel)
  have iso (x y : O) (hx : 3 ∣ x) (hy : 3 ∣ y) : ‖f x - f y‖ = ‖x - y‖ := by
    obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy; obtain ⟨u, _, H⟩ := divided c B x y
    change ‖ev c _ - ev c _‖ = _; rw [H, norm_mul, PadicInt.norm_units, mul_one]
  obtain ⟨z, hz⟩ := sur c a B 0; rw [mul_zero] at hz
  have closed : ∀ x : O, 3 ∣ x → 3 ∣ f x := by
    rintro _ ⟨x, rfl⟩; obtain ⟨t, ht⟩ := a
    use t + c 1 * x + 3 * tailD c x
    change ev c (3 * x) = _; rw [scale, ht]; ring
  refine ⟨A, B, closed, iso, ?_, ?_, 3 * z, dvd_mul_right _ _, ?_, hz, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩; obtain ⟨x, H⟩ := sur c a B y; exact ⟨3 * x, dvd_mul_right _ _, H⟩
  · obtain ⟨a, ha⟩ := a; exact quotient c B a ha
  · have h := congrArg (PadicInt.toZModPow 2) hz; rw [scale] at h
    simp only [map_add, map_mul, map_ofNat, map_zero, A] at h
    have b :
      (ZMod.castHom (show 3 ∣ 3 ^ 2 by decide) (ZMod 3)) (PadicInt.toZModPow 2 (c 1)) = 2 :=
      (compat _).trans B
    have C :
      ∀ v t l : ZMod (3 ^ 2),
        (ZMod.castHom (show 3 ∣ 3 ^ 2 by decide) (ZMod 3)) v = 2 →
          6 + 3 * v * t + 9 * l = 0 → 3 * t = 6 :=
      by decide +kernel
    rw [map_mul, map_ofNat]; exact C _ _ _ b h
  · intro x hx H; have e := iso x (3 * z) hx (dvd_mul_right _ _);
    rw [H, show f (3 * z) = 0 from hz, sub_zero, norm_zero] at e
    exact sub_eq_zero.mp (norm_eq_zero.mp e.symm)
  · rintro _ ⟨x, rfl⟩ k u hu; obtain ⟨v, hv, h⟩ := divided c B x z
    rw [hz, sub_zero, hu] at h
    have H : (f (3 * x) : ℚ_[3]) = (3 : ℚ_[3]) ^ (k : ℤ) * ((↑(u * v) : O) : ℚ_[3]) := by
      change ((ev c (3 * x) : O) : ℚ_[3]) = _;
      rw [h, zpow_natCast, Units.val_mul, PadicInt.coe_mul, PadicInt.coe_mul,
        PadicInt.coe_mul, PadicInt.coe_pow];
      rw [show ((3 : O) : ℚ_[3]) = 3 from PadicInt.coe_natCast 3]; ring
    rw [H];
    have sq := Padic.isSquare_zpow_mul_iff_of_ne_two (p := 3) (by decide) (k : ℤ) (u * v)
    apply sq.trans; rw [Int.even_natCast, Units.val_mul, map_mul, hv]
    apply and_congr_right; intro _
    have ne := (residue _).mp u.isUnit
    exact (by decide +kernel : ∀ y : ZMod 3, y ≠ 0 → (IsSquare (y * 2) ↔ y = 2)) _ ne

end MetaMathlibExt
