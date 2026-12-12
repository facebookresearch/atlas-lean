/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import MathlibExt.InformationTheory.HammingBallVolume
import Mathlib.Tactic

/-!
# Binary Reed–Muller codes at proportional order

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§9.5, Exercise 9.8, p. 185; The exercise asks for a binary Reed–Muller family with powers of the
length specified for its rate and relative distance. Here proportional order is rounded down and
the powers are proved as logarithmic limits, not exact finite equalities. -/

public section

namespace Cslib.CodingTheory.ProportionalBinaryReedMuller

open LinearCode Module Finset Real Filter Topology
open scoped ENat

private abbrev B := ZMod 2
private abbrev Points (m : ℕ) := Fin m → B
private abbrev Word (m : ℕ) := Points m → B

private def constant (m : ℕ) : LinearCode B (Points m) :=
  (LinearMap.const : B →ₗ[B] Word m).range

private def join {m : ℕ} (U V : LinearCode B (Points m)) : (U × V) →ₗ[B] Word (m + 1) where
  toFun a x := a.1.val (Fin.tail x) + x 0 * a.2.val (Fin.tail x)
  map_add' a b := by ext; simp; ring
  map_smul' s a := by ext; simp; ring

/-- **Binary Reed–Muller evaluation code in recursive coordinates.** The evaluation points
are the $2^m$ binary vectors. With no variables or with degree bound zero, take the constant
functions. At positive order $r+1$ with $m+1$ variables, evaluate $u+x_0v$ where $u,v$ are
independently chosen lower-dimensional words of orders $r+1,r$, respectively. This builds
multilinear polynomials of degree at most the specified order; orders above $m$ are allowed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§9.5, Exercise 9.8, p. 185; The exercise asks for binary Reed–Muller parameters at proportional
order. Here the finite code is built recursively by evaluating u+x₀v on the binary cube, with
constant functions at order zero and no restriction that the order be at most the number of
variables. -/
def binaryRM : (m r : ℕ) → LinearCode (ZMod 2) (Fin m → ZMod 2)
  | 0, _ => constant 0
  | m + 1, 0 => constant (m + 1)
  | m + 1, r + 1 => (join (binaryRM m (r + 1)) (binaryRM m r)).range

private theorem join_zero {m : ℕ} {U V : LinearCode B (Points m)} (a : U × V) (x : Points m) :
    join U V a (Fin.cons 0 x) = a.1.val x := by simp [join]

private theorem join_one {m : ℕ} {U V : LinearCode B (Points m)} (a : U × V) (x : Points m) :
    join U V a (Fin.cons 1 x) = a.1.val x + a.2.val x := by simp [join]

private theorem join_inj {m : ℕ} (U V : LinearCode B (Points m)) :
    Function.Injective (join U V) := by
  intro a b he
  have hu : a.1 = b.1 := Subtype.ext (funext fun x ↦ by
    simpa only [join_zero] using congrFun he (Fin.cons 0 x))
  refine Prod.ext hu (Subtype.ext (funext fun x ↦ ?_))
  have h := congrFun he (Fin.cons 1 x)
  simpa only [join_one, hu, add_right_inj] using h

private theorem dim_const (m : ℕ) : finrank B (constant m) = 1 := by
  have h : Function.Injective (LinearMap.const : B →ₗ[B] Word m) := fun _ _ he ↦ congrFun he 0
  rw [constant, LinearMap.finrank_range_of_inj h, Module.finrank_self]

private theorem dimension (m r : ℕ) :
    finrank B (binaryRM m r) = ∑ i ∈ range (r + 1), m.choose i := by
  induction m generalizing r with
  | zero =>
    rw [binaryRM, dim_const, sum_range_succ']; simp
  | succ m ih =>
    cases r with
    | zero => rw [binaryRM, dim_const]; simp
    | succ r =>
      rw [binaryRM, LinearMap.finrank_range_of_inj (join_inj ..), Module.finrank_prod, ih, ih]
      conv_rhs => rw [sum_range_succ']
      simp_rw [Nat.choose_succ_succ, sum_add_distrib]
      rw [sum_range_succ' (m.choose) (r + 1)]; simp; omega

private theorem norm_split {m : ℕ} {U V : LinearCode B (Points m)} (a : U × V) :
    hammingNorm (join U V a) = hammingNorm a.1.val + hammingNorm (a.1.val + a.2.val) := by
  simp only [hammingNorm, card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ B)).sum_comp, Fintype.sum_prod_type]
  rw [show ∀ f : B → ℕ, ∑ b, f b = f 0 + f 1 from Fin.sum_univ_two]
  simp only [Fin.consEquiv_apply, join_zero, join_one, Pi.add_apply]

private theorem const_weight (m : ℕ) (b : B) (hb : b ≠ 0) :
    hammingNorm ((LinearMap.const : B →ₗ[B] Word m) b) = 2 ^ m := by
  simp [hammingNorm, hb, ZMod.card]

private def WeightSpec {m : ℕ} (U : LinearCode B (Points m)) (d : ℕ) :=
  (∀ x ∈ U, x ≠ 0 → d ≤ hammingNorm x) ∧ ∃ x ∈ U, x ≠ 0 ∧ hammingNorm x = d

private theorem constant_spec (m : ℕ) : WeightSpec (constant m) (2 ^ m) := by
  constructor
  · rintro _ ⟨b,rfl⟩ hb
    exact (const_weight m b (fun h ↦ hb (by rw [h, map_zero]))).ge
  · refine ⟨_, ⟨1,rfl⟩, ?_, const_weight m 1 one_ne_zero⟩
    exact fun h ↦ one_ne_zero (congrFun h (0 : Points m))

private theorem weights (m r : ℕ) : WeightSpec (binaryRM m r) (2 ^ (m - r)) := by
  induction m generalizing r with
  | zero => simpa [binaryRM] using constant_spec 0
  | succ m ih =>
    cases r with
    | zero => simpa [binaryRM] using constant_spec (m + 1)
    | succ r =>
      rw [binaryRM, Nat.succ_sub_succ_eq_sub]
      let U := binaryRM m (r + 1)
      let V := binaryRM m r
      constructor
      · rintro _ ⟨a,rfl⟩ hne
        rw [norm_split]
        by_cases hv : a.2.val = 0
        · have hu : a.1.val ≠ 0 := by
            intro h; apply hne; ext x; simp [join, h, hv]
          have h := (ih (r + 1)).1 a.1.val a.1.property hu
          rw [hv, add_zero]
          have hexp : m - r ≤ (m - (r + 1)) + 1 := by omega
          have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
          rw [pow_succ] at hh; omega
        · have hw := (ih r).1 a.2.val a.2.property hv
          have hs := hammingDist_triangle a.1.val (0 : Word m) (a.1.val + a.2.val)
          rw [hammingDist_eq_hammingNorm, neg_add_cancel_left] at hs
          simpa only [hammingDist_zero_right, hammingDist_zero_left] using hw.trans hs
      · obtain ⟨v,hv,hne,hw⟩ := (ih r).2
        let a : U × V := (0, ⟨v,hv⟩)
        refine ⟨join U V a, ⟨a,rfl⟩, ?_, ?_⟩
        · intro h; apply hne; funext x
          simpa [a, join_one] using congrFun h (Fin.cons 1 x)
        · rw [norm_split]; simpa [a] using hw

/-- **Dimension and minimum distance of the recursive binary code.** In $m$ binary variables
and natural order $r$, the code has dimension $\sum_{j=0}^r\binom mj$ and minimum Hamming
distance $2^{m-r}$. Subtraction in that exponent truncates at zero: for $r\ge m$ the distance
is one, while the dimension sum already contains all $2^m$ monomials. The minimum is attained.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§9.5, Exercise 9.8, p. 185; The exercise asks about the rate and relative distance as powers of
block length. Here the finite recursive code has dimension Σ_{j≤r} binom(m,j) and exact attained
distance 2^{max(0,m−r)}, including the full-space case r≥m. -/
theorem parameters (m r : ℕ) : finrank (ZMod 2) (binaryRM m r) = ∑ j ∈ range (r + 1), m.choose j ∧
    (binaryRM m r).minDist = ((2 ^ (m - r) : ℕ) : ℕ∞) := by
  refine ⟨dimension m r, ?_⟩
  rw [minDist_eq_minWeight]
  obtain ⟨hl,x,hx,hne,he⟩ := weights m r
  exact le_antisymm (he ▸ minWeight_le hx hne) (le_minWeight_iff.mpr fun c hc h ↦ by
    exact_mod_cast hl c hc h)

open MathlibExt.InformationTheory.HammingBallVolume

private theorem dim_pos (m r : ℕ) : 0 < finrank B (binaryRM m r) := by
  change 1 ≤ _
  rw [dimension]
  simpa only [Nat.choose_zero_right] using single_le_sum (f := m.choose) (fun _ _ ↦ Nat.zero_le _)
    (show 0 ∈ range (r + 1) by simp)

private theorem log_dim_limit {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2) :
    Tendsto (fun m : ℕ ↦ log (finrank B (binaryRM m ⌊τ * m⌋₊)) / m) atTop (𝓝 (binEntropy τ)) := by
  let D (m : ℕ) := finrank B (binaryRM m ⌊τ * m⌋₊)
  have hpos (m : ℕ) : 0 < (D m : ℝ) := Nat.cast_pos.mpr (dim_pos ..)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := sum_choose_mul_pow_ge_exp (q := 2) (by decide) hτ.le
    (show τ ≤ 1 by linarith) (half_pos hε)
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hm)
  have hlo : exp (m * binEntropy τ - ε / 2 * m) ≤ D m := by
    simpa [D, dimension] using hN m (le_of_max_le_left hm)
  have hhi : (D m : ℝ) ≤ exp (m * binEntropy τ) := by
    have hv := sum_choose_mul_pow_le_exp (q := 2) (n := m) (by decide) hτ.le
      (by norm_num; exact hhalf.le) (Nat.floor_le (mul_nonneg hτ.le hm'.le))
    simpa [D, dimension] using hv
  change dist (log (D m) / m) (binEntropy τ) < ε
  rw [Real.dist_eq, abs_lt]
  have h1 := (le_log_iff_exp_le (hpos m)).mpr hlo
  have h2 := (log_le_iff_le_exp (hpos m)).mpr hhi
  constructor
  · have := (le_div_iff₀ hm').mpr (show (binEntropy τ - ε / 2) * m ≤ log (D m) by linarith)
    linarith
  · have := (div_le_iff₀ hm').mpr (show log (D m) ≤ binEntropy τ * m by linarith)
    linarith

private theorem floor_limit {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun m : ℕ ↦ (⌊τ * m⌋₊ : ℝ) / m) atTop (𝓝 τ) := by
  have hlow := (tendsto_const_nhds (x := τ)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun m : ℕ ↦ τ - 1 / m)
    (h := fun _ ↦ τ) (by simpa using hlow) tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    apply (le_div_iff₀ hp).mpr
    rw [sub_mul, one_div_mul_cancel hp.ne']; linarith [Nat.lt_floor_add_one (τ * m)]
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (Nat.floor_le (mul_nonneg hτ (Nat.cast_nonneg _)))

/-- **Rate and relative-distance exponents at proportional binary order.** Fix $0<\tau<1/2$.
At length $N=2^m$ choose order $r=\lfloor\tau m\rfloor$ and let $R$ be the binary dimension
divided by $N$, and $\delta$ the minimum Hamming distance divided by $N$. As $m$ increases,
$\ln R/\ln N\to H_2(\tau)-1$ and $\ln\delta/\ln N\to-\tau$, where $H_2$ is binary entropy in
bits. These are exponent limits, not exact powers: the binomial volume has subexponential
factors, and rounding the order changes the exact distance. The minimum distance is finite,
so its natural-number projection here does not discard an infinite value.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§9.5, Exercise 9.8, p. 185; The exercise asks for length exponents H₂(τ)−1 and −τ for 0<τ<1/2.
Here for r=⌊τm⌋ and N=2^m the limits are ln R/ln N→H₂(τ)−1 and ln δ/ln N→−τ with binary entropy
in bits; rounding and the finite binomial sum are retained before taking limits. -/
theorem proportional_exponents {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2) :
    let C (m : ℕ) := binaryRM m ⌊τ * m⌋₊
    let N (m : ℕ) := (2 : ℝ) ^ m
    Tendsto (fun m ↦ log (finrank (ZMod 2) (C m) / N m) / log (N m)) atTop
      (𝓝 (binEntropy τ / log 2 - 1)) ∧
    Tendsto (fun m ↦ log ((C m).minDist.toNat / N m) / log (N m)) atTop (𝓝 (-τ)) := by
  have hl : 0 < log 2 := log_pos one_lt_two
  constructor
  · apply (((log_dim_limit hτ hhalf).div_const (log 2)).sub_const 1).congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let K := finrank B (binaryRM m ⌊τ * m⌋₊)
    have hp : (0 : ℝ) < K := Nat.cast_pos.mpr (dim_pos ..)
    change log K / m / log 2 - 1 = log ((K : ℝ) / 2 ^ m) / log (2 ^ m)
    rw [log_div hp.ne' (by positivity), log_pow]; field_simp
  · apply (floor_limit hτ.le).neg.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hr : ⌊τ * m⌋₊ ≤ m := Nat.floor_le_of_le (by nlinarith : τ * m ≤ m)
    let r := ⌊τ * (m : ℝ)⌋₊
    have hd : (binaryRM m r).minDist.toNat = 2 ^ (m - r) :=
      congrArg ENat.toNat (parameters m r).2
    change -((r : ℝ) / m) = log (((binaryRM m r).minDist.toNat : ℝ) / 2 ^ m) / log (2 ^ m)
    rw [hd, Nat.cast_pow, Nat.cast_ofNat, log_div (by positivity) (by positivity), log_pow,
      log_pow, Nat.cast_sub hr]
    field_simp; dsimp [r]; rw [mul_comm τ]; ring

end Cslib.CodingTheory.ProportionalBinaryReedMuller
