/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CleanLatticeParallelogram

/-!
# Convergent vectors in the quarters of a clean lattice parallelogram

For coprime natural numbers `a` and `n` with `1 ≤ a < n`, the convergent vectors `v_i` of
`n / a` at natural indices `i` strictly before its least termination index satisfy the following.
For even `i`, `v_i` lies in the lower-left quarter `P₁` and its reflection `(a + 1, n) - v_i`
lies in the upper-right quarter `P₃`. For odd `i`, the translate `v_i + (1, 0)` lies in the
lower-right quarter `P₂` and its reflection lies in the upper-left quarter `P₄`. The proof
bounds the numerator and the signed approximation error, then constructs the parallelogram
coefficients.

Source: Gabriel Khan, Mizan R. Khan, Riaz R. Khan, and Peng Zhao, *A Geometric Relationship
between Continued Fractions and Clean Lattice Parallelograms*, INTEGERS 26 (2026), Article A10
(arXiv:2401.04356), Lemma 8 (`integers-2026-A10-lem-8`).
-/

namespace MetaMathlibExt

open GenContFract
open GenContFract (of)

private theorem numerator_mono {x : ℚ} (hx : 1 ≤ x) (j : ℕ) :
    0 ≤ ((of x).contsAux j).a ∧
      ((of x).contsAux j).a ≤ ((of x).contsAux (j + 1)).a := by
  induction j with
  | zero =>
    change 0 ≤ (1 : ℚ) ∧ 1 ≤ (⌊x⌋ : ℚ)
    exact ⟨by norm_num, by exact_mod_cast (Int.le_floor.mpr hx : (1 : ℤ) ≤ ⌊x⌋)⟩
  | succ j ih =>
    have hpos := ih.1.trans ih.2
    refine ⟨hpos, ?_⟩
    cases hs : (of x).s.get? j with
    | none => rw [contsAux_stable_step_of_terminated hs]
    | some gp =>
      have ha := of_partNum_eq_one (partNum_eq_s_a hs)
      have hb := of_one_le_get?_partDen (partDen_eq_s_b hs)
      rw [contsAux_recurrence hs rfl rfl]
      simp only [ha, one_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) hpos]

private theorem integral_continuants (x : ℚ) (j : ℕ) :
    ∃ A B : ℤ, (of x).contsAux j = ⟨A, B⟩ := by
  induction j using Nat.twoStepInduction with
  | zero => exact ⟨1, 0, by simp⟩
  | one => exact ⟨⌊x⌋, 1, by simp⟩
  | more j ih₀ ih₁ =>
    obtain ⟨A, B, hAB⟩ := ih₀
    obtain ⟨C, D, hCD⟩ := ih₁
    cases hs : (of x).s.get? j with
    | none => exact ⟨C, D, (contsAux_stable_step_of_terminated hs).trans hCD⟩
    | some gp =>
      obtain ⟨ha, q, hb⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
      exact ⟨q * C + A, q * D + B,
        by simp [contsAux_recurrence hs hAB hCD, ha, hb]⟩

private theorem denominator_pos {x : ℚ} {j : ℕ} (hj : ¬(of x).TerminatedAt j) :
    0 < (of x).dens j := by
  have hb := succ_nth_fib_le_of_nth_den (Or.inr
    (fun h => hj (terminated_stable (Nat.sub_le j 1) h)))
  exact lt_of_lt_of_le (by exact_mod_cast (Nat.fib_pos.mpr (Nat.succ_pos j))) hb

private theorem last_denominator {x : ℚ} {j : ℕ}
    (ht : (of x).TerminatedAt (j + 1))
    {gp : GenContFract.Pair ℚ} (hs : (of x).s.get? j = some gp) : 2 ≤ gp.b := by
  obtain ⟨p, hp, hpb⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hs
  obtain ⟨q, hq, hq0, hqp⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp hp
  have hn := of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mp ht
  have hp0 : p.fr = 0 := by
    rcases IntFractPair.succ_nth_stream_eq_none_iff.mp hn with h | ⟨p', hp', hp'0⟩
    · rw [hp] at h
      contradiction
    · have : p' = p := Option.some.inj (hp'.symm.trans hp)
      simpa [this] using hp'0
  have hqpos : 0 < q.fr := (IntFractPair.nth_stream_fr_nonneg hq).lt_of_ne' hq0
  have hinv : 1 < q.fr⁻¹ := (one_lt_inv₀ hqpos).mpr
    (IntFractPair.nth_stream_fr_lt_one hq)
  have heq : q.fr⁻¹ = (p.b : ℚ) := by
    have hfr : q.fr⁻¹ - (p.b : ℚ) = 0 := by
      simpa only [← hqp, IntFractPair.of, Int.fract] using hp0
    exact sub_eq_zero.mp hfr
  have hpb2 : 2 ≤ p.b := by
    have : (1 : ℚ) < (p.b : ℚ) := by simpa [heq] using hinv
    exact_mod_cast this
  rw [← hpb]
  exact_mod_cast hpb2

private theorem terminal_continuants {a n m : ℕ} (ha : 1 ≤ a)
    (hcop : Nat.Coprime a n)
    (hm : IsLeast {k | (of ((n : ℚ) / a)).TerminatedAt k} m) (hm0 : 0 < m) :
    (of ((n : ℚ) / a)).nums m = n ∧ (of ((n : ℚ) / a)).dens m = a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm0)
  have hk : ¬(of ((n : ℚ) / a)).TerminatedAt k := fun h => by
    have := hm.2 h
    omega
  obtain ⟨A, B, hAB⟩ := integral_continuants ((n : ℚ) / a) (k + 2)
  obtain ⟨C, D, hCD⟩ := integral_continuants ((n : ℚ) / a) (k + 1)
  have hB : 0 < B := by
    have hb := succ_nth_fib_le_of_nth_den (v := (n : ℚ) / a) (n := k + 1)
      (Or.inr (by simpa using hk))
    have hb0 : (0 : ℚ) < (of ((n : ℚ) / a)).dens (k + 1) :=
      lt_of_lt_of_le (by exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < k + 2))) hb
    simpa only [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, hAB, Int.cast_pos] using hb0
  have hdet := (SimpContFract.of ((n : ℚ) / a)).determinant hk
  change (of ((n : ℚ) / a)).nums k * (of ((n : ℚ) / a)).dens (k + 1) -
    (of ((n : ℚ) / a)).dens k * (of ((n : ℚ) / a)).nums (k + 1) = (-1 : ℚ) ^ (k + 1) at hdet
  simp only [num_eq_conts_a, den_eq_conts_b, nth_cont_eq_succ_nth_contAux, hAB, hCD] at hdet
  have hdetZ : C * B - D * A = (-1 : ℤ) ^ (k + 1) := by exact_mod_cast hdet
  have hx := of_correctness_of_terminatedAt hm.1
  rw [conv_eq_num_div_den, num_eq_conts_a, den_eq_conts_b,
    nth_cont_eq_succ_nth_contAux, hAB] at hx
  obtain ⟨c, hA, hB'⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den A hB.ne'
  rw [← hx] at hA hB'
  have hna : Nat.Coprime (n : ℤ).natAbs (a : ℤ).natAbs := by simpa using hcop.symm
  have haZ : (0 : ℤ) < a := by omega
  have hnnum : ((n : ℚ) / a).num = (n : ℤ) := by
    simpa only [Int.cast_natCast] using Rat.num_div_eq_of_coprime haZ hna
  have handen : (((n : ℚ) / a).den : ℤ) = a := by
    simpa only [Int.cast_natCast] using Rat.den_div_eq_of_coprime haZ hna
  rw [hnnum] at hA
  rw [handen] at hB'
  have hcpos : 0 < c := by nlinarith
  have hcdvd : c ∣ (-1 : ℤ) ^ (k + 1) := by
    refine ⟨C * a - D * n, ?_⟩
    rw [hA, hB'] at hdetZ
    nlinarith [hdetZ]
  have hc1 : c ∣ 1 := by
    rcases neg_one_pow_eq_or ℤ (k + 1) with h | h
    · simpa [h] using hcdvd
    · simpa [h] using hcdvd
  have hc : c = 1 := Int.eq_one_of_dvd_one hcpos.le hc1
  simp only [hc, one_mul] at hA hB'
  simp only [num_eq_conts_a, den_eq_conts_b, nth_cont_eq_succ_nth_contAux, hAB]
  exact ⟨by exact_mod_cast hA, by exact_mod_cast hB'⟩

private theorem numerator_half {a n m : ℕ} (ha : 1 ≤ a) (han : a < n)
    (hcop : Nat.Coprime a n)
    (hm : IsLeast {k | (of ((n : ℚ) / a)).TerminatedAt k} m) {i : ℕ} (hi : i < m) :
    0 ≤ (of ((n : ℚ) / a)).nums i ∧ 2 * (of ((n : ℚ) / a)).nums i ≤ n := by
  have hx : 1 ≤ (n : ℚ) / a := (le_div_iff₀ (by exact_mod_cast (by omega : 0 < a))).mpr
    (by simpa only [one_mul] using (Nat.cast_le.mpr han.le : (a : ℚ) ≤ n))
  have hmono : Monotone (fun j => ((of ((n : ℚ) / a)).contsAux j).a) :=
    monotone_nat_of_le_succ (fun j => (numerator_mono hx j).2)
  have hterminal := (terminal_continuants ha hcop hm (by omega)).1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk : ¬(of ((n : ℚ) / a)).TerminatedAt k := fun h => by
    have := hm.2 h
    omega
  obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.mp hk
  have hq := last_denominator hm.1 hs
  have hnum0 := (numerator_mono hx k).1
  have hnum1 := (numerator_mono hx (k + 1)).1
  have hle := hmono (by omega : i + 1 ≤ k + 1)
  have hrec := contsAux_recurrence hs rfl rfl
  have hgp := of_partNum_eq_one (partNum_eq_s_a hs)
  simp only [hgp, one_mul] at hrec
  constructor
  · exact (numerator_mono hx (i + 1)).1
  · rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux]
    rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, hrec] at hterminal
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) hnum1]

private theorem horizontal_bounds {x : ℚ} (hx : 1 < x) {i : ℕ}
    (hi : ¬(of x).TerminatedAt i) :
    |(of x).dens i - (of x).nums i / x| ≤ 1 / 2 ∧
      (Even i → 0 ≤ (of x).dens i - (of x).nums i / x) ∧
      (Odd i → (of x).dens i - (of x).nums i / x ≤ 0) := by
  let B := (of x).dens i
  let A := (of x).nums i
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hB : 0 < B := denominator_pos hi
  have hdelta : B - A / x = (x - (of x).convs i) * B / x := by
    rw [conv_eq_num_div_den]
    change B - A / x = (x - A / B) * B / x
    field_simp
  obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.mp hi
  obtain ⟨p, hp, _⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hs
  obtain ⟨q, hq, hq0, _⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp hp
  have hqpos : 0 < q.fr := (IntFractPair.nth_stream_fr_nonneg hq).lt_of_ne' hq0
  have hprev : 0 ≤ ((of x).contsAux i).b := zero_le_of_contsAux_b
  have hden : 0 < B * (q.fr⁻¹ * B + ((of x).contsAux i).b) := by positivity
  have he := sub_convs_eq hq
  simp only [hq0, ite_false] at he
  change x - (of x).convs i =
    (-1) ^ i / (B * (q.fr⁻¹ * B + ((of x).contsAux i).b)) at he
  refine ⟨?_, ?_, ?_⟩
  · change |B - A / x| ≤ 1 / 2
    by_cases hi0 : i = 0
    · subst i
      change |(of x).dens 0 - (of x).nums 0 / x| ≤ 1 / 2
      simp only [zeroth_den_eq_one, zeroth_num_eq_h, of_h_eq_floor]
      have hfloor : (1 : ℚ) ≤ ⌊x⌋ := by
        exact_mod_cast (Int.le_floor.mpr hx.le : (1 : ℤ) ≤ ⌊x⌋)
      have hlow : 0 ≤ 1 - (⌊x⌋ : ℚ) / x := by
        exact sub_nonneg.mpr ((div_le_one hx0).mpr (Int.floor_le x))
      rw [abs_of_nonneg hlow]
      have htop := Int.lt_floor_add_one x
      have hmul : (⌊x⌋ : ℚ) / x * x = ⌊x⌋ := div_mul_cancel₀ _ hx0.ne'
      nlinarith
    · have hbnext := succ_nth_fib_le_of_nth_den (v := x) (n := i + 1)
        (Or.inr (by simpa using hi))
      have hfib : (2 : ℚ) ≤ Nat.fib (i + 2) := by
        exact_mod_cast (Nat.fib_mono (by omega : 3 ≤ i + 2))
      have hnext : (2 : ℚ) ≤ (of x).dens (i + 1) := hfib.trans hbnext
      have hnext0 : 0 < (of x).dens (i + 1) := by linarith
      calc
        |B - A / x| = |x - (of x).convs i| * B / x := by
          rw [hdelta, abs_div, abs_mul, abs_of_pos hB, abs_of_pos hx0]
        _ ≤ (1 / (B * (of x).dens (i + 1))) * B / x := by
          gcongr
          exact abs_sub_convs_le hi
        _ = 1 / (x * (of x).dens (i + 1)) := by field_simp
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  · intro hEven
    change 0 ≤ B - A / x
    rw [hdelta, he, hEven.neg_one_pow]
    positivity
  · intro hOdd
    change B - A / x ≤ 0
    rw [hdelta, he, hOdd.neg_one_pow]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le) hB.le)
      hx0.le

/-- **Convergent vectors in the quarters of $P_{a,n}$.** Let $1 \le a < n$ be coprime integers,
let $n / a = [q_0; q_1, \dots, q_m]$ be the regular continued fraction of $n / a$, where $m$ is
the least index at which it terminates, and let $v_i$ be its convergent vectors. The lines
$y = (n / a)(x - 1/2)$ and $y = n / 2$ cut the parallelogram $P_{a,n}$ with vertices $(0, 0)$,
$(1, 0)$, $(a, n)$, $(a + 1, n)$ into four closed parallelograms: $P_1$ (lower left), spanned by
$(1/2, 0)$ and $(a/2, n/2)$, and its translates $P_2 = P_1 + (1/2, 0)$ (lower right),
$P_3 = P_1 + ((a + 1)/2, n/2)$ (upper right) and $P_4 = P_1 + (a/2, n/2)$ (upper left). Let
$S(p) = (a + 1, n) - p$. Then for every $i$ with $0 \le i < m$: if $i$ is even, then
$v_i \in P_1$ and $S(v_i) \in P_3$; if $i$ is odd, then $v_i + (1, 0) \in P_2$ and
$S(v_i + (1, 0)) \in P_4$.

These points form the sets $V_1$ and $V_2$ of the paper.

Source: Gabriel Khan, Mizan R. Khan, Riaz R. Khan, and Peng Zhao, *A Geometric Relationship
between Continued Fractions and Clean Lattice Parallelograms*, INTEGERS 26 (2026), Article A10,
Lemma 8 (`integers-2026-A10-lem-8`). -/
public theorem convergentVec_mem_quarters {a n m : ℕ} (ha : 1 ≤ a) (han : a < n)
    (hcop : Nat.Coprime a n)
    (hm : IsLeast {k | (GenContFract.of ((n : ℚ) / a)).TerminatedAt k} m) {i : ℕ} (him : i < m) :
    let P₁ := latticeParallelogram ((1 / 2 : ℝ), 0) ((a : ℝ) / 2, (n : ℝ) / 2)
    let S : ℝ × ℝ → ℝ × ℝ := fun p => ((a + 1 : ℝ) - p.1, (n : ℝ) - p.2)
    let v := convergentVec ((n : ℚ) / a) i
    (Even i → v ∈ P₁ ∧ S v ∈ (· + ((1 / 2 : ℝ) + a / 2, (n : ℝ) / 2)) '' P₁) ∧
      (Odd i → v + (1, 0) ∈ (· + ((1 / 2 : ℝ), 0)) '' P₁ ∧
        S (v + (1, 0)) ∈ (· + ((a : ℝ) / 2, (n : ℝ) / 2)) '' P₁)
    := by
  intro P₁ S v
  let x := (n : ℚ) / a
  let A : ℝ := (of x).nums i
  let B : ℝ := (of x).dens i
  let d := B - (a : ℝ) * A / n
  let U : ℝ × ℝ := (1 / 2, 0)
  let V : ℝ × ℝ := ((a : ℝ) / 2, (n : ℝ) / 2)
  have haQ : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx : 1 < x := (lt_div_iff₀ haQ).mpr (by simpa using (Nat.cast_lt.mpr han : (a : ℚ) < n))
  have hi : ¬(of x).TerminatedAt i := fun h => by
    have := hm.2 h
    omega
  have hheight := numerator_half ha han hcop hm him
  have hA0 : 0 ≤ A := by
    dsimp only [A, x]
    exact_mod_cast hheight.1
  have hAhalf : 2 * A ≤ n := by
    dsimp only [A, x]
    exact_mod_cast hheight.2
  have hhorizontal := horizontal_bounds hx hi
  have hcast : (((of x).dens i - (of x).nums i / x : ℚ) : ℝ) = d := by
    dsimp only [d, A, B, x]
    push_cast
    field_simp
  have hdabs : |d| ≤ 1 / 2 := by
    rw [← hcast]
    have h : ((|(of x).dens i - (of x).nums i / x| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hhorizontal.1
    simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hdabs
  have hv : v = (B, A) := by
    simp [v, A, B, x, convergentVec, show (i : ℤ) ≠ -2 by omega,
      show (i : ℤ) ≠ -1 by omega]
  have ht0 : 0 ≤ 2 * A / n := div_nonneg (by linarith) hnR.le
  have ht1 : 2 * A / n ≤ 1 := (div_le_one hnR).mpr hAhalf
  have reflect (p z : ℝ × ℝ) (hp : p ∈ P₁) :
      S (p + z) ∈ (· + (U + V - z)) '' P₁ := by
    obtain ⟨s, t, hs0, hs1, ht0, ht1, hp⟩ := hp
    refine ⟨(1 - s) • U + (1 - t) • V,
      ⟨1 - s, 1 - t, by linarith, by linarith, by linarith, by linarith, rfl⟩, ?_⟩
    rw [hp]
    ext <;> dsimp [S, U, V] <;> ring
  constructor
  · intro heven
    have hd0 : 0 ≤ d := by
      rw [← hcast]
      exact_mod_cast hhorizontal.2.1 heven
    have hp : v ∈ P₁ := by
      refine ⟨2 * d, 2 * A / n, by linarith, by linarith, ht0, ht1, ?_⟩
      rw [hv]
      apply Prod.ext
      · change B = (2 * d) * (1 / 2) + (2 * A / n) * ((a : ℝ) / 2)
        dsimp [d]
        ring
      · change A = (2 * d) * 0 + (2 * A / n) * ((n : ℝ) / 2)
        field_simp
        ring
    exact ⟨hp, by simpa [U, V] using reflect v 0 hp⟩
  · intro hodd
    have hd0 : d ≤ 0 := by
      rw [← hcast]
      exact_mod_cast hhorizontal.2.2 hodd
    have hp : v + U ∈ P₁ := by
      refine ⟨2 * d + 1, 2 * A / n, by linarith, by linarith, ht0, ht1, ?_⟩
      rw [hv]
      apply Prod.ext
      · change B + 1 / 2 = (2 * d + 1) * (1 / 2) + (2 * A / n) * ((a : ℝ) / 2)
        dsimp [d]
        ring
      · change A + 0 = (2 * d + 1) * 0 + (2 * A / n) * ((n : ℝ) / 2)
        field_simp
        ring
    have hu : (v + U) + U = v + (1, 0) := by
      ext <;> dsimp [U] <;> ring
    refine ⟨⟨v + U, hp, hu⟩, ?_⟩
    simpa only [hu, add_sub_cancel_left, V] using reflect (v + U) U hp

end MetaMathlibExt
