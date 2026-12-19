/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.HilbertSymbol.TwoFormula
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Newton iteration for seventeen in the dyadic field -/

namespace MetaMathlibExt
open Filter
open scoped Topology
private abbrev K :=
  ℚ_[2]

private noncomputable abbrev N (x : K) :=
  (x + 17 / x) / 2

private lemma root : ∃ r : ℤ_[2], r ^ 2 = 17 ∧ PadicInt.toZModPow 2 r = 1 := by
  obtain ⟨s, S⟩ :=
    PadicInt.isSquare_of_toZModPow_three_eq_one (w := 17) (by rw [map_ofNat]; decide)
  have R := congrArg (PadicInt.toZModPow 2) S; simp only [map_ofNat, map_mul] at R
  have h : ∀ z : ZMod 4, 17 = z * z → z = 1 ∨ -z = 1 := by decide
  rcases h _ R with H | H
  · exact ⟨s, by simpa [pow_two] using S.symm, H⟩
  · exact ⟨-s, by simpa [pow_two] using S.symm, by rw [map_neg, H]⟩

private lemma one17 : ‖(17 : K)‖ = 1 := by
  have h : (17 : K).valuation = 0 := by
    rw [show (17 : K) = (↑(17 : ℕ) : K) by norm_num, Padic.valuation_natCast,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬2 ∣ 17)];
    rfl
  rw [Padic.norm_eq_zpow_neg_valuation (by norm_num : (17 : K) ≠ 0), h]; norm_num

private lemma twoV : (2 : K).valuation = 1 :=
  Padic.valuation_p (p := 2)

private lemma vDiv {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x / y).valuation = x.valuation - y.valuation := by
  rw [div_eq_mul_inv, Padic.valuation_mul hx (inv_ne_zero hy), Padic.valuation_inv]; ring

private lemma oneOfRoot {r : K} (R : r ^ 2 = 17) : ‖r‖ = 1 := by
  have H := congrArg norm R;
  rw [norm_pow, one17] at H; nlinarith [norm_nonneg r]

private lemma rootStep {r : K} (R : r ^ 2 = 17) : N r = r := by
  have h : r ≠ 0 := by intro H; rw [H] at R; norm_num at R
  dsimp [N]; field_simp; linear_combination -R

private lemma normSame {x r : K} (R : ‖r‖ = 1) (H : ‖x - r‖ < 1) : ‖x‖ = 1 := by
  have T := Padic.add_eq_max_of_ne (show ‖x - r‖ ≠ ‖r‖ by rw [R]; exact H.ne);
  rw [sub_add_cancel, R, max_eq_right H.le] at T; exact T

private lemma rootNear {a r : K} (R : r ^ 2 = 17) (H : ‖a - r‖ < (1 / 2 : ℝ)) (A : a ≠ r) :
    (∀ m : ℕ,
        N^[m] a ≠ r ∧
          ‖N^[m] a‖ = 1 ∧
            ‖N^[m] a - r‖ ≤ ‖a - r‖ * (2 * ‖a - r‖) ^ m ∧
              (N^[m] a - r).valuation = 1 + 2 ^ m * ((a - r).valuation - 1)) ∧
      Tendsto (fun m : ℕ ↦ N^[m] a) atTop (𝓝 r) := by
  have r1 := oneOfRoot R; have a1 := normSame r1 (lt_trans H (by norm_num));
  have norm2 : ‖(2 : K)‖ = 1 / 2 := by simpa [one_div] using Padic.norm_p (p := 2)
  have inv (m : ℕ) :
    N^[m] a ≠ r ∧
      ‖N^[m] a‖ = 1 ∧
        ‖N^[m] a - r‖ ≤ ‖a - r‖ * (2 * ‖a - r‖) ^ m ∧
          (N^[m] a - r).valuation = 1 + 2 ^ m * ((a - r).valuation - 1) := by
    induction m with
    | zero => simpa using And.intro A a1
    | succ m ih =>
      obtain ⟨nz, u, b, v⟩ := ih; let x := N^[m] a;
      have xn : x ≠ 0 := by
        intro E; change ‖x‖ = 1 at u; rw [E, norm_zero] at u;
        norm_num at u
      have E : N x - r = (x - r) ^ 2 / (2 * x) := by
        dsimp [N]; field_simp;
        linear_combination -R
      have D : ‖x - r‖ ≤ ‖a - r‖ :=
        b.trans
          (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) (by linarith)))
      have nE : N x ≠ r :=
        sub_ne_zero.mp
          (E ▸
            div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr nz)) (mul_ne_zero (by norm_num) xn))
      have S : ‖N x - r‖ = 2 * ‖x - r‖ ^ 2 := by
        rw [E, norm_div, norm_pow, norm_mul, norm2, show ‖x‖ = 1 from u]; ring
      have small : ‖N x - r‖ ≤ ‖x - r‖ := by
        rw [S];
        nlinarith [mul_nonneg (norm_nonneg (x - r)) (show 0 ≤ 1 - 2 * ‖x - r‖ by linarith)]
      have xv : x.valuation = 0 := by
        have J := Padic.norm_eq_zpow_neg_valuation xn;
        rw [show ‖x‖ = 1 from u] at J;
        have F :=
          (zpow_right_inj₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)).mp
            ((zpow_zero _).trans J);
        omega
      rw [Function.iterate_succ_apply'];
      refine ⟨nE, normSame r1 (by linarith [small.trans D]), ?_, ?_⟩
      · rw [S, pow_succ];
        calc
          _ ≤ (2 * ‖a - r‖) * (‖a - r‖ * (2 * ‖a - r‖) ^ m) := by
            nlinarith [mul_le_mul D b (norm_nonneg (x - r)) (norm_nonneg (a - r))]
          _ = _ := by ring
      · rw [E, vDiv (pow_ne_zero _ (sub_ne_zero.mpr nz)) (mul_ne_zero (by norm_num) xn),
          Padic.valuation_pow, Padic.valuation_mul (by norm_num : (2 : K) ≠ 0) xn, twoV, xv,
          show (x - r).valuation = _ from v, pow_succ];
        ring
  refine ⟨inv, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (inv m).2.2.1)
  simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 2 * ‖a - r‖)
          (by linarith)).const_mul
      ‖a - r‖

private lemma minVal {x y : K} (X : x ≠ 0) (Y : y ≠ 0) (ne : x.valuation ≠ y.valuation) :
    x + y ≠ 0 ∧ (x + y).valuation = min x.valuation y.valuation := by
  have NX := Padic.norm_eq_zpow_neg_valuation X;
  have NY := Padic.norm_eq_zpow_neg_valuation Y; norm_num only [Nat.cast_ofNat] at NX NY
  have H : ‖x‖ ≠ ‖y‖ := by
    rw [NX, NY]; intro E;
    have T := (zpow_right_inj₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)).mp E; omega
  have B := Padic.add_eq_max_of_ne H;
  have n : x + y ≠ 0 := fun Z ↦
    (norm_pos_iff.mpr X).not_ge (by rw [Z, norm_zero] at B; exact (le_max_left ..).trans B.ge)
  refine ⟨n, ?_⟩; rw [Padic.norm_eq_zpow_neg_valuation n, NX, NY] at B;
  norm_num only [Nat.cast_ofNat] at B
  rcases lt_or_gt_of_ne ne with C | C
  · rw [max_eq_left ((zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)),
      min_eq_left C.le] at *;
    have T := (zpow_right_inj₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)).mp B; omega
  · rw [max_eq_right ((zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)),
      min_eq_right C.le] at *;
    have T := (zpow_right_inj₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)).mp B; omega

private lemma chooseNear {a : K} (H : ‖a‖ = 1) {s : ℤ_[2]} (S : s ^ 2 = 17)
    (V : PadicInt.toZModPow 2 s = 1) : ∃! r : K, r ^ 2 = 17 ∧ ‖a - r‖ < 1 / 2 := by
  let z : ℤ_[2] := ⟨a, H.le⟩; let ρ := PadicInt.toZModPow (p := 2) 2
  have U := (PadicInt.isUnit_iff.mpr (show ‖z‖ = 1 from H)).map ρ;
  obtain ⟨u, T⟩ := isUnit_iff_exists_inv.mp U
  have C : ρ z = 1 ∨ ρ z = -1 :=
    (by decide : ∀ x y : ZMod 4, x * y = 1 → x = 1 ∨ x = -1) _ _ T
  have near {v : ℤ_[2]} (E : ρ z = ρ v) : ‖a - (v : K)‖ < 1 / 2 := by
    have D : z - v ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 2} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub]; exact sub_eq_zero.mpr E
    have Q := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr D
    change ‖a - (v : K)‖ ≤ (↑(2 : ℕ) : ℝ) ^ (-(↑(2 : ℕ) : ℤ)) at Q; norm_num at Q; linarith
  have roots : ∃ r : K, r ^ 2 = 17 ∧ ‖a - r‖ < 1 / 2 := by
    rcases C with C | C
    · exact
        ⟨s, by
          simpa only [PadicInt.coe_pow,
            show ((17 : ℤ_[2]) : K) = (17 : K) from PadicInt.coe_natCast 17] using
            congrArg (fun t : ℤ_[2] ↦ (t : K)) S,
          near (C.trans V.symm)⟩
    · exact
        ⟨(-s : ℤ_[2]), by
          rw [PadicInt.coe_neg, neg_sq];
          simpa only [PadicInt.coe_pow,
            show ((17 : ℤ_[2]) : K) = (17 : K) from PadicInt.coe_natCast 17] using
            congrArg (fun t : ℤ_[2] ↦ (t : K)) S,
          near (by rw [map_neg]; exact C.trans (congrArg Neg.neg V.symm))⟩
  obtain ⟨r, R, L⟩ := roots; refine ⟨r, ⟨R, L⟩, ?_⟩; rintro v ⟨vR, vL⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (vR.trans R.symm) with e | rfl
  · exact e
  · exfalso; have D := Padic.nonarchimedean (a - (-r)) (-(a - r));
    rw [norm_neg, show a - -r + -(a - r) = 2 * r by ring, norm_mul, oneOfRoot R, mul_one] at D
    have t : ‖(2 : K)‖ = 1 / 2 := by simpa [one_div] using Padic.norm_p (p := 2)
    rw [t] at D; exact (max_lt vL L).not_ge D

private lemma escape {a : K} (A : a ≠ 0) (V : a.valuation ≠ 0) :
    N a ≠ 0 ∧ (N a).valuation = -|a.valuation| - 1 := by
  have val17 : (17 : K).valuation = 0 := by
    rw [show (17 : K) = (↑(17 : ℕ) : K) by norm_num, Padic.valuation_natCast,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬2 ∣ 17)];
    rfl
  have E : (17 / a).valuation = -a.valuation := by rw [vDiv (by norm_num) A, val17, zero_sub]
  obtain ⟨S, T⟩ := minVal A (div_ne_zero (by norm_num : (17 : K) ≠ 0) A) (by rw [E]; omega)
  refine ⟨div_ne_zero S (by norm_num), ?_⟩; rw [N, vDiv S (by norm_num), twoV, T, E];
  rcases lt_or_gt_of_ne V with H | H <;>
    simp [abs_of_neg, abs_of_pos, H, Int.le_of_lt H]

/-- **Newton basins for the dyadic square root of seventeen.**

For the iteration $x\mapsto(x+17/x)/2$ the two roots are fixed. Each unit seed selects the
root in its residue class modulo four. Unless already at that root, its error valuation after
$m$ steps is $1+2^m(v_2(a-r)-1)$, so convergence is quadratic. Every nonzero nonunit seed
escapes: at step $m\ge1$ its valuation is $-|v_2(a)|-m$.

Source: Keith Conrad, [Hensel's Lemma](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf#page=10),
Example 5.2. The all-seed error and escape formulas are derived here. -/
public theorem dyadic_newton_basins_seventeen :
    let N (x : ℚ_[2]) := (x + 17 / x) / 2
    (∃ s : ℤ_[2],
        s ^ 2 = 17 ∧
          PadicInt.toZModPow 2 s = 1 ∧
            ∀ x : ℚ_[2], x ^ 2 = 17 ↔ x = (s : ℚ_[2]) ∨ x = -(s : ℚ_[2])) ∧
      (∀ r : ℚ_[2], r ^ 2 = 17 → N r = r) ∧
        (∀ a : ℚ_[2],
            ‖a‖ = 1 →
              ∃! r : ℚ_[2],
                r ^ 2 = 17 ∧
                  ‖a - r‖ < 1 / 2 ∧
                    Tendsto (fun m : ℕ ↦ N^[m] a) atTop (𝓝 r) ∧
                      (a ≠ r →
                        ∀ m : ℕ,
                          (N^[m] a - r).valuation = 1 + 2 ^ m * ((a - r).valuation - 1))) ∧
          (∀ a : ℚ_[2],
            a ≠ 0 →
              a.valuation ≠ 0 →
                ∀ m : ℕ, (N^[m + 1] a).valuation = -|a.valuation| - (m + 1)) := by
  obtain ⟨s, S, V⟩ := root;
  have R : (s : K) ^ 2 = 17 := by
    simpa only [PadicInt.coe_pow,
      show ((17 : ℤ_[2]) : K) = (17 : K) from PadicInt.coe_natCast 17] using
      congrArg (fun t : ℤ_[2] ↦ (t : K)) S
  refine ⟨⟨s, S, V, fun x ↦ ?_⟩, fun r h ↦ rootStep h, ?_, ?_⟩
  · rw [← R, sq_eq_sq_iff_eq_or_eq_neg]
  · intro a A; obtain ⟨r, ⟨h, L⟩, U⟩ := chooseNear A S V;
    refine ⟨r, ⟨h, L, ?_, fun d m ↦ ((rootNear h L d).1 m).2.2.2⟩, fun y H ↦ U y ⟨H.1, H.2.1⟩⟩
    by_cases d : a = r
    · subst a; have F : ∀ m : ℕ, N^[m] r = r := fun m ↦ Function.iterate_fixed (rootStep h) m;
      simpa only [F] using (tendsto_const_nhds (x := r) (f := atTop (α := ℕ)))
    · exact (rootNear h L d).2
  · intro a A V m;
    have H (k : ℕ) : N^[k + 1] a ≠ 0 ∧ (N^[k + 1] a).valuation = -|a.valuation| - (k + 1) := by
      induction k with
      | zero => simpa using escape A V
      | succ k ih =>
        rw [Function.iterate_succ_apply'];
        obtain ⟨n, v⟩ := escape ih.1 (by rw [ih.2]; have := abs_nonneg a.valuation; omega);
        rw [ih.2, abs_of_neg (by have := abs_nonneg a.valuation; omega)] at v;
        refine ⟨n, ?_⟩; push_cast at *; omega
    exact (H m).2

end MetaMathlibExt
