/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Pell
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! # Small generators at the primes over seven in the real quadratic ring of two -/
namespace MetaMathlibExt
namespace BalancedSeven
noncomputable section
private instance sevenPrime : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private instance nonsquareTwo : Zsqrtd.Nonsquare 2 :=
  ⟨fun n h ↦ by rcases le_or_gt n 1 with H | H <;> nlinarith⟩

private abbrev R :=
  Zsqrtd 2

private instance ringDomain : IsDomain R := by
  change IsDomain (Zsqrtd ((2 : ℕ) : ℤ));
  infer_instance

private abbrev A : R :=
  ⟨3, 1⟩

private abbrev B : R :=
  ⟨3, -1⟩

private def e : Rˣ :=
  ⟨⟨1, 1⟩, ⟨-1, 1⟩, by decide, by decide⟩

private abbrev f :=
  Pell.Solution₁.mk (d := 2) 3 2 (by decide)

private lemma fundamental : Pell.IsFundamental f := by
  refine ⟨by decide, by decide, ?_⟩; intro t ht; change 3 ≤ t.x; by_contra! H;
  have hx : t.x = 2 := by omega
  have he := t.prop; rw [hx] at he; omega

private lemma normone (v : Rˣ) (V : v.val.norm = 1) : ∃ n : ℤ, v = e ^ n ∨ v = -(e ^ n) := by
  let t : Pell.Solution₁ 2 := ⟨v.val, Zsqrtd.norm_eq_one_iff_mem_unitary.mp V⟩;
  let g : Pell.Solution₁ 2 →* Rˣ := Unitary.toUnits; have T : g t = v := Units.ext rfl;
  have E : g f = e ^ 2 := Units.ext (by decide +kernel);
  have neg (a : Pell.Solution₁ 2) : g (-a) = -g a := Units.ext rfl
  obtain ⟨m, M | M⟩ := fundamental.eq_zpow_or_neg_zpow t
  · use 2 * m; left; rw [← T, M, map_zpow, E, zpow_mul]; rfl
  · use 2 * m; right; rw [← T, M, neg, map_zpow, E, zpow_mul]; rfl

private lemma units (v : Rˣ) : ∃ n : ℤ, v = e ^ n ∨ v = -(e ^ n) := by
  rcases Int.isUnit_iff.mp ((Zsqrtd.isUnit_iff_norm_isUnit v.val).mp v.isUnit) with V | V
  · exact normone v V
  · have H : (v * e).val.norm = 1 := by rw [Units.val_mul, Zsqrtd.norm_mul, V]; decide
    obtain ⟨n, h | h⟩ := normone (v * e) H
    · use n - 1; left; apply mul_right_cancel (b := e); rw [h, ← zpow_add_one, sub_add_cancel]
    · use n - 1; right; apply mul_right_cancel (b := e);
      rw [h, neg_mul, ← zpow_add_one, sub_add_cancel]

private abbrev rt :=
  Real.sqrt 2

private abbrev ep : ℝ :=
  1 + rt

private abbrev a : ℝ :=
  3 + rt

private abbrev b : ℝ :=
  3 - rt

private lemma sq : rt ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private lemma bounds : 1 < rt ∧ rt < 2 := by
  constructor <;> nlinarith [sq, Real.sqrt_nonneg 2]

private def plus : R →+* ℝ :=
  Zsqrtd.lift ⟨rt, by change rt * rt = (2 : ℝ); nlinarith [sq]⟩

private def minus : R →+* ℝ :=
  Zsqrtd.lift ⟨-rt, by push_cast; linear_combination sq⟩

private abbrev v (a' b' : ℕ) (n : ℤ) : R :=
  A ^ a' * B ^ b' * (e ^ n).val

private def height (z : R) : ℝ :=
  max |plus z| |minus z|

private abbrev τ :=
  Real.log (a / b) / (2 * Real.log ep)

private lemma plusE (n : ℤ) : plus (e ^ n).val = ep ^ n := by
  change ((Units.map plus.toMonoidHom (e ^ n)).val : ℝ) = _;
  rw [map_zpow, Units.val_zpow_eq_zpow_val]; congr 1;
  change (1 : ℤ) + ((1 : ℤ) : ℝ) * rt = ep; push_cast; ring

private lemma irrationalTau : Irrational τ := by
  rintro ⟨q, Q⟩; have Ep : 1 < ep := by dsimp [ep]; linarith [bounds.1]
  have Bp : 0 < b := by dsimp [b]; linarith [bounds.2]
  have Ap : 0 < a := by dsimp [a]; linarith [bounds.1]
  have L := Real.log_pos Ep; have D : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  change (q : ℝ) = τ at Q;
  rw [Rat.cast_def, div_eq_div_iff D.ne' (by positivity), Real.log_div Ap.ne' Bp.ne'] at Q
  have T : Real.log (a ^ q.den) = Real.log (b ^ q.den * ep ^ (2 * q.num)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_zpow];
    push_cast; linear_combination -Q
  have V : a ^ q.den = b ^ q.den * ep ^ (2 * q.num) :=
    Real.log_injOn_pos (by apply Set.mem_Ioi.mpr; positivity)
      (by apply Set.mem_Ioi.mpr; positivity) T
  have i : Function.Injective plus := by
    apply Zsqrtd.lift_injective; intro n H
    have N : n ≤ -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
    rcases N with h | rfl | rfl | rfl | h <;> nlinarith
  have eq : A ^ q.den = B ^ q.den * (e ^ (2 * q.num)).val := by
    apply i;
    rw [map_mul, map_pow, map_pow, plusE]; simpa [plus, A, B, a, b, sub_eq_add_neg] using V
  let r : R →+* ZMod 7 := Zsqrtd.lift ⟨4, by decide⟩; have R0 : r A = 0 := by decide
  have R1 : r B ≠ 0 := by decide
  have Q := congrArg r eq; rw [map_mul, map_pow, map_pow, R0, zero_pow q.den_ne_zero] at Q;
  exact (mul_ne_zero (pow_ne_zero _ R1) (((e ^ (2 * q.num)).isUnit.map r).ne_zero)) Q.symm

private abbrev delta (x : ℝ) :=
  |x - (round x : ℤ)|

private lemma uniqueNear (n : ℤ) : delta ((n : ℝ) * τ) < 1 / 2 := by
  by_cases N : n = 0; · simp [N, delta]
  apply lt_of_le_of_ne (abs_sub_round _); intro eq;
  have H : Irrational ((n : ℝ) * τ) := irrationalTau.intCast_mul N;
  let z := round ((n : ℝ) * τ); change |(n : ℝ) * τ - z| = 1 / 2 at eq
  rcases abs_eq_abs.mp (eq.trans (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).symm) with h | h
  · apply H.ne_rat (z + 1 / 2); push_cast; linarith
  · apply H.ne_rat (z - 1 / 2); push_cast; linarith

private lemma formula (u v' : ℕ) (k : ℤ) :
    height (v u v' k) = (Real.sqrt 7) ^ (u + v') * ep ^ |((u : ℝ) - v') * τ + k| := by
  have ep0 : 1 < ep := by dsimp [ep]; linarith [bounds.1]
  have b0 : 0 < b := by dsimp [b]; linarith [bounds.2]
  have a0 : 0 < a := by dsimp [a]; linarith [bounds.1]
  have c : |minus (e ^ k).val| = ep ^ (-k) := by
    change |(Units.map minus.toMonoidHom (e ^ k)).val| = _;
    rw [map_zpow, Units.val_zpow_eq_zpow_val, abs_zpow, zpow_neg];
    have T : |minus (e.val)| = ep⁻¹ := by
      simp only [minus, e, Zsqrtd.lift_apply_apply, Int.cast_one, one_mul];
      rw [abs_of_neg (by linarith [bounds.1]), ← one_div,
        eq_div_iff (by positivity : ep ≠ 0)];
      dsimp [ep]; linear_combination sq
    change |minus e.val| ^ k = _; rw [T, inv_zpow]
  have U : plus A = a := by simp [plus, A, a]
  have V : plus B = b := by simp [plus, B, b, sub_eq_add_neg]
  have W : minus A = b := by simp [minus, A, b, sub_eq_add_neg]
  have Z : minus B = a := by simp [minus, B, a]
  have H : a * b = 7 := by dsimp [a, b]; linear_combination -sq
  let S := Real.sqrt 7; have s0 : 0 < S := by dsimp [S]; positivity
  have l : 2 * Real.log S = Real.log a + Real.log b := by
    rw [← Real.log_mul a0.ne' b0.ne', H]; dsimp [S]; rw [Real.log_sqrt (by norm_num)]; ring
  let d := ((u : ℝ) - v') * τ + k
  have T :
    2 * Real.log ep * d = ((u : ℝ) - v') * (Real.log a - Real.log b) + 2 * k * Real.log ep :=
    by
    dsimp [d, τ]; rw [Real.log_div a0.ne' b0.ne'];
    field_simp [ne_of_gt (Real.log_pos ep0)]
  have first : a ^ u * b ^ v' * ep ^ k = S ^ (u + v') * ep ^ d := by
    apply
      Real.log_injOn_pos (by apply Set.mem_Ioi.mpr; positivity)
        (by apply Set.mem_Ioi.mpr; positivity);
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_zpow,
      Real.log_pow, Real.log_rpow (by positivity)];
    push_cast; linear_combination -((u : ℝ) + v') / 2 * l - T / 2
  have second : b ^ u * a ^ v' * ep ^ (-k) = S ^ (u + v') * ep ^ (-d) := by
    apply
      Real.log_injOn_pos (by apply Set.mem_Ioi.mpr; positivity)
        (by apply Set.mem_Ioi.mpr; positivity);
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_zpow,
      Real.log_pow, Real.log_rpow (by positivity)];
    push_cast; linear_combination -((u : ℝ) + v') / 2 * l + T / 2
  dsimp only [height, v];
  simp only [map_mul, map_pow, U, V, W, Z, plusE, abs_mul, abs_pow, abs_of_pos a0,
    abs_of_pos b0, abs_of_pos (zpow_pos (lt_trans zero_lt_one ep0) k), c];
  rw [first, second]; change max _ _ = S ^ (u + v') * ep ^ |d|; rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h, max_eq_left]; gcongr <;> linarith
  · rw [abs_of_nonpos h, max_eq_right]; gcongr <;> linarith

private lemma normorbit (j : ℤ) : ‖j • (↑τ : AddCircle (1 : ℝ))‖ = delta ((j : ℝ) * τ) := by
  rw [← AddCircle.coe_zsmul, AddCircle.norm_eq]; simp [delta, zsmul_eq_mul]

private lemma density :
    IsLUB (Set.range fun n : ℕ ↦ ep ^ (delta ((n : ℝ) * τ))) (Real.sqrt ep) := by
  have E : 1 < ep := by dsimp [ep]; linarith [bounds.1]
  have H : DenseRange (fun j : ℤ ↦ j • (↑τ : AddCircle (1 : ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrationalTau)
  let g (x : AddCircle (1 : ℝ)) := ep ^ ‖x‖;
  have C : Continuous g :=
    (Real.continuous_const_rpow (by positivity : ep ≠ 0)).comp continuous_norm
  have half : ‖((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ = 1 / 2 := by
    rw [AddCircle.norm_eq];
    norm_num [round_eq]
  constructor
  · rintro x ⟨n, rfl⟩; rw [Real.sqrt_eq_rpow];
    exact Real.rpow_le_rpow_of_exponent_le E.le (abs_sub_round _)
  · intro b B;
    have all (j : ℤ) : g (j • (↑τ : AddCircle (1 : ℝ))) ≤ b := by
      have bn := B (Set.mem_range_self j.natAbs);
      have J : ‖j • (↑τ : AddCircle (1 : ℝ))‖ = delta ((j.natAbs : ℝ) * τ) := by
        cases j with
        | ofNat n => simpa using normorbit (n : ℤ)
        | negSucc n =>
          change ‖(-(n + 1 : ℤ)) • (↑τ : AddCircle (1 : ℝ))‖ = delta ((↑(n + 1 : ℕ) : ℝ) * τ);
          rw [neg_zsmul, norm_neg, normorbit]; push_cast; rfl
      simpa only [g, J] using bn
    have cl : IsClosed {x : AddCircle (1 : ℝ) | g x ≤ b} := isClosed_le C continuous_const
    have all' : ∀ x : AddCircle (1 : ℝ), g x ≤ b := fun x ↦
      cl.closure_subset_iff.mpr (Set.range_subset_iff.mpr all) (H x)
    simpa only [g, half, ← Real.sqrt_eq_rpow] using all' ((1 / 2 : ℝ) : AddCircle (1 : ℝ))

private def opt (u v' : ℕ) : ℤ :=
  -round (((u : ℝ) - v') * τ)

private lemma negheight (z : R) : height (-z) = height z := by simp [height]

private lemma opt_formula (u v' : ℕ) :
    height (v u v' (opt u v')) = (Real.sqrt 7) ^ (u + v') * ep ^ delta (((u : ℝ) - v') * τ) :=
  by simp only [opt, formula, Int.cast_neg, delta, sub_eq_add_neg]

private lemma optimal (u v' : ℕ) (z : R)
    (H : Ideal.span {A ^ u * B ^ v'} = Ideal.span { z }) :
    height (v u v' (opt u v')) ≤ height z ∧
      (height z = height (v u v' (opt u v')) ↔
        z = v u v' (opt u v') ∨ z = -(v u v' (opt u v'))) := by
  have E : 1 < ep := by dsimp [ep]; linarith [bounds.1]
  let x := ((u : ℝ) - v') * τ
  have strict : delta x < 1 / 2 := by
    simpa only [Int.cast_sub, Int.cast_natCast] using uniqueNear ((u : ℤ) - v')
  have low (k : ℤ) : height (v u v' (opt u v')) ≤ height (v u v' k) := by
    rw [opt_formula, formula]; apply mul_le_mul_of_nonneg_left _ (by positivity);
    apply Real.rpow_le_rpow_of_exponent_le E.le; simpa [delta] using (round_le x (-k))
  have uniq (k : ℤ) (eq : height (v u v' k) = height (v u v' (opt u v'))) : k = opt u v' := by
    rw [opt_formula, formula] at eq;
    have T : |x + k| = delta x :=
      (Real.rpow_right_inj (lt_trans zero_lt_one E) E.ne').mp
        (mul_left_cancel₀ (by positivity) eq)
    have h : round x = -k :=
      round_eq_iff.mpr
        (by
          have J := abs_lt.mp (T.trans_lt strict); simp only [Set.mem_Ico, Int.cast_neg];
          constructor <;> linarith)
    change k = -round x; omega
  obtain ⟨w, W⟩ := Ideal.span_singleton_eq_span_singleton.mp H;
  obtain ⟨k, K | K⟩ := units w <;> rw [K] at W
  · change v u v' k = z at W; subst z; use low k; constructor
    · intro eq; rw [uniq k eq]; exact Or.inl rfl
    · rintro (h | h)
      · exact congrArg height h
      · rw [h, negheight]
  · change A ^ u * B ^ v' * (-(e ^ k).val) = z at W; rw [mul_neg] at W;
    change -(v u v' k) = z at W; subst z; rw [negheight]; use low k; constructor
    · intro eq; rw [uniq k eq]; exact Or.inr rfl
    · rintro (h | h) <;> simpa only [negheight] using congrArg height h

private lemma one_exp : opt 1 0 = -1 := by
  have E : 1 < ep := by dsimp [ep]; linarith [bounds.1]
  have Ap : 0 < a := by dsimp [a]; linarith [bounds.1]
  have Bp : 0 < b := by dsimp [b]; linarith [bounds.2]
  have r : ep < a / b := (lt_div_iff₀ Bp).mpr (by dsimp [ep, a, b]; nlinarith [sq, bounds.2])
  have t : a / b < ep ^ 3 :=
    (div_lt_iff₀ Bp).mpr
      (by
        dsimp [a, b, ep];
        nlinarith [sq, show rt ^ 3 = 2 * rt by linear_combination rt * sq,
          show rt ^ 4 = 4 by linear_combination (rt ^ 2 + 2) * sq, bounds.1])
  have L := Real.log_pos E; have l := Real.log_lt_log (lt_trans zero_lt_one E) r;
  have h := Real.log_lt_log (div_pos Ap Bp) t; rw [Real.log_pow] at h
  simp only [opt, Nat.cast_one, Nat.cast_zero, sub_zero, one_mul]; congr 1;
  apply round_eq_iff.mpr; simp only [Set.mem_Ico, Int.cast_one];
  change
    1 - 1 / 2 ≤ Real.log (a / b) / (2 * Real.log ep) ∧
      Real.log (a / b) / (2 * Real.log ep) < 1 + 1 / 2;
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr; linarith
  · apply (div_lt_iff₀ (by positivity)).mpr; norm_num at *; linarith

end
end BalancedSeven
open BalancedSeven

/-- **The smallest generators at the two primes over seven.**

Let $a,b$ be nonnegative integers, $P=3+\sqrt2$, $Q=3-\sqrt2$, and $E=1+\sqrt2$.
Among all generators of the ideal $(P)^a(Q)^b$ in $\mathbb Z[\sqrt2]$, minimize the larger
absolute value of the two real embeddings. The minimizers are exactly the two signs of
$P^aQ^b E^{-m}$, where $m$ is the nearest integer to $(a-b)t$ and
$t=\log(P/Q)/(2\log E)$. The minimum divided by $(\sqrt7)^{a+b}$ is
$E^{|(a-b)t-m|}$. For $a=1,b=0$ the two generators are the two signs of $2\sqrt2-1$.

Source: Keith Conrad, [Ostrowski for Number Fields](https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskinumbfield.pdf#page=2),
Example 2.6 gives the real embeddings. His [The Congruence Subgroup Problem for Units](https://kconrad.math.uconn.edu/blurbs/gradnumthy/chevalleyunit.pdf#page=3),
Example 5 gives the conjugate primes and the unit. The optimization is derived here. -/
public theorem archimedean_minimal_generators_above_seven (a b : ℕ) :
    let P : Zsqrtd 2 := ⟨3, 1⟩;
    let Q : Zsqrtd 2 := ⟨3, -1⟩;
    let E : (Zsqrtd 2)ˣ := ⟨⟨1, 1⟩, ⟨-1, 1⟩, by decide, by decide⟩
    let t :=
      Real.log ((3 + Real.sqrt 2) / (3 - Real.sqrt 2)) / (2 * Real.log (1 + Real.sqrt 2));
    let x := ((a : ℝ) - b) * t;
    let m := round x
    let w := P ^ a * Q ^ b * (E ^ (-m)).val;
    let h (z : Zsqrtd 2) :=
      max |(z.re : ℝ) + z.im * Real.sqrt 2| |(z.re : ℝ) - z.im * Real.sqrt 2|
    Ideal.span { w } = Ideal.span {P ^ a * Q ^ b} ∧
      h w = (Real.sqrt 7) ^ (a + b) * (1 + Real.sqrt 2) ^ |x - m| ∧
        (a = 1 → b = 0 → w = ⟨-1, 2⟩) ∧
          ∀ z : Zsqrtd 2,
            Ideal.span {P ^ a * Q ^ b} = Ideal.span { z } →
              h w ≤ h z ∧ (h z = h w ↔ z = w ∨ z = -w) := by
  let w := v a b (opt a b);
  have ht (z : Zsqrtd 2) :
    height z = max |(z.re : ℝ) + z.im * Real.sqrt 2| |(z.re : ℝ) - z.im * Real.sqrt 2| := by
    simp [height, plus, minus, Zsqrtd.lift_apply_apply, sub_eq_add_neg]
  dsimp only; change Ideal.span { w } = _ ∧ _;
  refine
    ⟨Ideal.span_singleton_eq_span_singleton.mpr (Associated.symm ⟨e ^ (opt a b), rfl⟩), ?_,
      ?_, ?_⟩
  · exact (ht w).symm.trans (opt_formula a b)
  · rintro rfl rfl; change v 1 0 (opt 1 0) = _; rw [one_exp]; decide
  · intro z H; rw [← ht, ← ht]; exact optimal a b z H

/-- **The sharp archimedean bound in the square-root-of-two ring.**

For $n\ge0$ divide the minimum generator height of $(3+\sqrt2)^n$ by $(\sqrt7)^n$.
The normalized minima have least value one and least upper bound $\sqrt{1+\sqrt2}$.
The upper bound is never attained, even if both conjugate primes are used with arbitrary
nonnegative exponents. Here the height is the larger absolute value of the two real embeddings.

Source: Keith Conrad, [The Congruence Subgroup Problem for Units](https://kconrad.math.uconn.edu/blurbs/gradnumthy/chevalleyunit.pdf#page=3),
Example 5, supplies the split primes over seven. The sharp bound follows here from the
irrationality of the logarithm ratio and density of its multiples on the circle. -/
public theorem sharp_normalized_bound_for_split_seven :
    let e := 1 + Real.sqrt 2;
    let t := Real.log ((3 + Real.sqrt 2) / (3 - Real.sqrt 2)) / (2 * Real.log e);
    let h (j : ℤ) := e ^ |(j : ℝ) * t - (round ((j : ℝ) * t) : ℤ)|
    IsLeast (Set.range fun n : ℕ ↦ h n) 1 ∧
      IsLUB (Set.range fun n : ℕ ↦ h n) (Real.sqrt e) ∧ ∀ j : ℤ, h j < Real.sqrt e := by
  have E : 1 < ep := by dsimp [ep]; linarith [bounds.1]
  refine ⟨⟨⟨0, by simp⟩, ?_⟩, ?_, ?_⟩
  · rintro x ⟨n, rfl⟩; apply Real.one_le_rpow E.le (abs_nonneg _)
  · simpa only [Int.cast_natCast] using density
  · intro j; change ep ^ delta ((j : ℝ) * τ) < Real.sqrt ep; rw [Real.sqrt_eq_rpow];
    exact Real.rpow_lt_rpow_of_exponent_lt E (uniqueNear j)

end MetaMathlibExt
