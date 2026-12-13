/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Sequences.Unimodal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A sharp zero-free unit-circle arc for unimodal polynomials

Horizontal layers of a nonnegative unimodal sequence are interval indicators containing a
common mode. After rotating the complex plane, all of their geometric sums have nonnegative
real part; it is strictly positive except for the full interval at the boundary angle.
-/

public noncomputable section
namespace Polynomial.UnimodalArc
open MathlibExt.Combinatorics.Sequences.Unimodal
open Finset Complex Real
open scoped Polynomial ComplexConjugate

private abbrev wave (x : ℝ) := Complex.exp ((x : ℂ) * I)

private lemma wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp [wave, add_mul, Complex.exp_add]

private lemma wave_sub (x y : ℝ) : wave (x - y) = wave x / wave y := by
  simp [wave, sub_mul, Complex.exp_sub]

private lemma wave_nat (x : ℝ) (k : ℕ) : wave (k * x) = wave x ^ k := by
  simp [wave, mul_assoc, Complex.exp_nat_mul]

private lemma wave_sin (x : ℝ) : wave x - wave (-x) = 2 * I * (Real.sin x : ℂ) := by
  simp only [wave, Complex.exp_mul_I, ofReal_neg, Complex.sin_neg, Complex.cos_neg,
    Complex.ofReal_sin]; ring

-- Center the geometric progression at its midpoint, leaving a real sine quotient.

private lemma progression (x : ℝ) (hx : Real.sin (x / 2) ≠ 0) (L k : ℕ) :
    (∑ j ∈ range k, wave x ^ (L + j)) = wave ((L + (k: ℝ) / 2 - 1 / 2) * x) *
      (Real.sin (k * x / 2) / Real.sin (x / 2) : ℝ) := by
  have den : (2:ℂ) * I * (Real.sin (x / 2):ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (ofReal_ne_zero.mpr hx)
  have key (u : ℝ) : wave (2 * u) - 1 = wave u * (2 * I * (Real.sin u : ℂ)) := by
    rw [← wave_sin]; rw [mul_sub, ← wave_add, ← wave_add]; simp [two_mul, wave]
  have fact : wave x - 1 = wave (x / 2) * (2 * I * (Real.sin (x / 2):ℂ)) := by
    simpa only [show 2 * (x / 2) = x by ring] using key (x / 2)
  have num : wave x ^ k - 1 = wave (k * x / 2) * (2 * I * (Real.sin (k * x / 2):ℂ)) := by
    rw [← wave_nat]; simpa only [show 2 * ((k: ℝ) * x / 2) = k * x by ring] using key (k * x / 2)
  have e := geom_sum_mul (wave x) k
  rw [fact, num] at e
  simp_rw [pow_add]; rw [← mul_sum, ← wave_nat]
  rw [show (L + (k: ℝ) / 2 - 1 / 2) * x = L * x + (k * x / 2 - x / 2) by ring, wave_add, wave_sub]
  rw [mul_assoc]; congr 1; rw [Complex.ofReal_div]
  have nz : wave (x / 2) ≠ 0 := Complex.exp_ne_zero _
  apply mul_right_cancel₀ (mul_ne_zero nz den); rw [e]
  generalize wave (x / 2) = d at nz ⊢
  have dh := Complex.ofReal_ne_zero.mpr hx
  generalize (Real.sin (x / 2) : ℂ) = b at dh ⊢
  field_simp

private def center (n u : ℕ) (x : ℝ) := x * (2 * u + n - 1) / 4

private abbrev wt (n u : ℕ) (x : ℝ) (j : ℕ) := (wave (-(center n u x)) * wave x ^ j).re

private lemma interval_formula {n u L R : ℕ} (hL : L ≤ u) (hR : u ≤ R) {x : ℝ}
    (hs : Real.sin (x / 2) ≠ 0) :
    (∑ j ∈ Icc L R, wt n u x j) = Real.cos (((L: ℝ) + R) * x / 2 - center n u x) *
      (Real.sin ((R + 1 - L : ℕ) * x / 2) / Real.sin (x / 2)) := by
  let k := R + 1 - L; have card : L + k = R + 1 := by dsimp [k]; omega
  have tr : ∑ j ∈ Icc L R, wave x ^ j = ∑ j ∈ range k, wave x ^ (L + j) := by
    rw [show Icc L R = Ico L (R + 1) by ext j; simp, ← card, sum_Ico_eq_sum_range]; simp
  have sum := progression x hs L k
  have e : wave (-center n u x) * (∑ j ∈ Icc L R, wave x ^ j) =
      wave (((L: ℝ) + R) * x / 2 - center n u x) * (Real.sin ((k: ℝ) * x / 2) / Real.sin (x / 2) :
        ℝ) := by
    rw [tr, sum, ← mul_assoc, ← wave_add]; congr 2; have hk : (L: ℝ) + k = R + 1 := by
      exact_mod_cast card
    nlinarith [congrArg (fun z : ℝ ↦ z * x) hk]
  have re := congrArg Complex.re e
  simpa only [mul_sum, re_sum, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re] using re

private lemma weights {n u L R : ℕ} (hn : 2 ≤ n) (hL : L ≤ u) (hR : u ≤ R) (hr : R < n)
    {x : ℝ} (pos : 0 < x) (cut : x ≤ 2 * π / n) :
    0 ≤ ∑ j ∈ Icc L R, wt n u x j ∧
      (0 < ∑ j ∈ Icc L R, wt n u x j ↔ x < 2 * π / n ∨ L ≠ 0 ∨ R + 1 ≠ n) := by
  have nt : (0: ℝ) < n := by positivity
  have top := (le_div_iff₀ nt).mp cut
  have nn : (2: ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_right nn pos.le, pi_pos])
  have lbound : (0: ℝ) ≤ L := by positivity
  have lu : (L: ℝ) ≤ u := by exact_mod_cast hL
  have ur : (u: ℝ) ≤ R := by exact_mod_cast hR
  have rn : (R: ℝ) + 1 ≤ n := by exact_mod_cast hr
  have cp : 0 < Real.cos (((L: ℝ) + R) * x / 2 - center n u x) := by
    apply Real.cos_pos_of_mem_Ioo; unfold center; constructor <;>
      nlinarith [mul_nonneg lbound pos.le, mul_le_mul_of_nonneg_right lu pos.le,
        mul_le_mul_of_nonneg_right ur pos.le, mul_le_mul_of_nonneg_right rn pos.le]
  rw [interval_formula hL hR hhalf.ne']; let k := R + 1 - L
  have kp : 0 < k := by dsimp [k]; omega
  have kn : k ≤ n := by dsimp [k]; omega
  have kk : (0: ℝ) < k := by exact_mod_cast kp
  have posarg : 0 < (k: ℝ) * x / 2 := by positivity
  have learg : (k: ℝ) * x / 2 ≤ π := by
    nlinarith [mul_le_mul_of_nonneg_right (show (k: ℝ) ≤ n by exact_mod_cast kn) pos.le]
  have nn' := Real.sin_nonneg_of_nonneg_of_le_pi posarg.le learg
  refine ⟨mul_nonneg cp.le (div_nonneg nn' hhalf.le), ?_⟩
  rw [mul_pos_iff_of_pos_left cp, div_pos_iff_of_pos_right hhalf]
  change 0 < Real.sin ((k: ℝ) * x / 2) ↔ _
  by_cases klt : k < n
  · have strict : (k: ℝ) * x / 2 < π := by
      nlinarith [mul_lt_mul_of_pos_right (show (k: ℝ) < n by exact_mod_cast klt) pos]
    have ne : L ≠ 0 ∨ R + 1 ≠ n := by dsimp [k] at klt; omega
    simp [Real.sin_pos_of_pos_of_lt_pi posarg strict, ne]
  · have eq : k = n := by omega
    have lr : L = 0 ∧ R + 1 = n := by dsimp [k] at eq; omega
    rw [eq, lr.1, lr.2]; simp only [ne_eq, not_true_eq_false, or_false]
    constructor
    · intro h; by_contra! ex; have e := cut.antisymm ex; rw [e] at h
      rw [show (n: ℝ) * (2 * π / n) / 2 = π by field_simp] at h; simp at h
    · intro lt; apply Real.sin_pos_of_pos_of_lt_pi (eq ▸ posarg)
      nlinarith [(lt_div_iff₀ nt).mp lt]

private abbrev rising (a : ℕ → ℝ) (u : ℕ) := ∀ i j, i ≤ j → j ≤ u → a i ≤ a j

private abbrev falling (a : ℕ → ℝ) (u n : ℕ) := ∀ i j, u ≤ i → i ≤ j → j < n → a j ≤ a i

private def occupied (a : ℕ → ℝ) (n : ℕ) : Finset ℕ := (range n).filter fun i ↦ 0 < a i

private abbrev score (a w : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, a i * w i

-- Peel off the lowest positive height. Its support is an interval through the mode;
-- subtracting it preserves unimodality and strictly reduces the number of positive entries.

private lemma layers {n u : ℕ} (hu : u < n) {w : ℕ → ℝ} {strict : Prop}
    (test : ∀ L R, L ≤ u → u ≤ R → R < n → 0 ≤ ∑ j ∈ Icc L R, w j ∧
      (0 < ∑ j ∈ Icc L R, w j ↔ strict ∨ L ≠ 0 ∨ R + 1 ≠ n))
    (a : ℕ → ℝ) (nn : ∀ i < n, 0 ≤ a i) (up : rising a u) (dn : falling a u n) :
    0 ≤ score a w n ∧ (score a w n = 0 → (∀ i < n, a i = a u) ∧ (strict → a u = 0)) := by
  classical
  let S := occupied a n
  have mem (i) : i ∈ S ↔ i < n ∧ 0 < a i := by simp [S, occupied]
  by_cases empty : S.Nonempty
  · obtain ⟨i, hi, minimal⟩ := exists_min_image S a empty
    let c := a i; have pos : 0 < c := ((mem i).mp hi).2
    let L := S.min' empty; let R := S.max' empty
    have lm := (mem L).mp (min'_mem S empty); have rm := (mem R).mp (max'_mem S empty)
    have iu : a i ≤ a u := by
      rcases le_total i u with h|h
      · exact up i u h le_rfl
      · exact dn u i le_rfl h ((mem i).mp hi).1
    have us : u ∈ S := (mem u).mpr ⟨hu, pos.trans_le iu⟩
    have lu : L ≤ u := min'_le _ _ us; have ur : u ≤ R := le_max' _ _ us
    have interval : S = Icc L R := by
      ext j; constructor
      · exact fun h ↦ mem_Icc.mpr ⟨min'_le _ _ h, le_max' _ _ h⟩
      · intro h; obtain ⟨lj, jr⟩ := mem_Icc.mp h
        refine (mem j).mpr ⟨jr.trans_lt rm.1, ?_⟩
        rcases le_total j u with ju|uj
        · exact lm.2.trans_le (up L j lj ju)
        · exact rm.2.trans_le (dn j R uj jr rm.1)
    let b (j : ℕ) := max (a j - c) 0
    have bn (j) (_ : j < n) : 0 ≤ b j := le_max_right ..
    have bu : rising b u := fun i j ij ju ↦ max_le_max_right 0 (sub_le_sub_right (up _ _ ij ju) _)
    have bd : falling b u n := fun i j ui ij jn ↦ max_le_max_right 0 (sub_le_sub_right
      (dn _ _ ui ij jn) _)
    have bg (j) (h : j ∈ S) : b j = a j - c := max_eq_left (sub_nonneg.mpr (minimal _ h))
    have out (j) (hj : j < n) (hs : j ∉ S) : a j = 0 := (not_lt.mp (fun ht ↦ hs ((mem j).mpr ⟨hj,
      ht⟩))).antisymm (nn j hj)
    have dec : (occupied b n).card < (occupied a n).card := by
      apply card_lt_card; apply (ssubset_iff_of_subset ?_).mpr ⟨i, hi, ?_⟩
      · intro j hj; obtain ⟨jn, hb⟩ : j < n ∧ 0 < b j := by simpa [occupied] using hj
        apply (mem j).mpr; refine ⟨jn, ?_⟩; by_contra! h
        simp [b, max_eq_right (by linarith : a j - c ≤ 0)] at hb
      · simp [occupied, b, c]
    obtain ⟨bnw, brigid⟩ := layers hu test b bn bu bd
    have decomp (j) (hj : j < n) : a j = b j + if j ∈ S then c else 0 := by
      by_cases js : j ∈ S
      · rw [ite_eq_left js, bg j js]; ring
      · simp [js, b, out j hj js, pos.le]
    have sum : score a w n = score b w n + c * ∑ j ∈ Icc L R, w j := by
      change ∑ j ∈ range n, a j * w j = _
      calc
        _ = ∑ j ∈ range n, (b j + (if j ∈ S then c else 0)) * w j :=
          sum_congr rfl (fun j hj ↦ congrArg (· * w j) (decomp j (mem_range.mp hj)))
        _ = _ := by simp only [add_mul, sum_add_distrib, ite_mul, zero_mul]; congr 1
                    rw [← sum_filter, show (range n).filter (·∈S) = S by ext j; simp [S, occupied],
                      interval, mul_sum]
    have th := test L R lu ur rm.1
    have z := mul_nonneg pos.le th.1
    refine ⟨sum ▸ add_nonneg bnw z, ?_⟩
    intro zero; rw [sum] at zero
    obtain ⟨hconst, _⟩ := brigid (by linarith)
    have block : ¬ (strict ∨ L ≠ 0 ∨ R + 1 ≠ n) := fun h ↦ (mul_pos pos (th.2.mpr h)).not_ge
      (by linarith)
    push Not at block
    have all (j) (hj : j < n) : j ∈ S := by rw [interval]; exact mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨?_, fun hh ↦ (block.1 hh).elim⟩
    intro j hj; have h := hconst j hj; rw [bg j (all j hj), bg u us] at h; linarith
  · have zero (j) (hj : j < n) : a j = 0 := by
      apply le_antisymm _ (nn j hj); exact not_lt.mp (fun ht ↦ empty ⟨j, (mem j).mpr ⟨hj, ht⟩⟩)
    refine ⟨?_, fun _ ↦ ⟨fun j hj ↦ (zero j hj).trans (zero u hu).symm, fun _ ↦ zero u hu⟩⟩
    change 0 ≤ ∑ j ∈ range n, a j * w j
    rw [sum_eq_zero fun j hj ↦ by rw [zero j (mem_range.mp hj), zero_mul]]
termination_by (occupied a n).card

private lemma monotone_arms {a : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n) (h : IsUnimodal a (n - 1)) :
    ∃ u < n, rising a u ∧ falling a u n := by
  obtain ⟨u, hu, up, dn⟩ := h
  refine ⟨u, by omega, ?_, ?_⟩
  · intro i j ij; induction j, ij using Nat.le_induction with
    | base => simp
    | succ j ij ih => intro h; exact (ih (by omega)).trans (up j (by omega))
  · intro i j ui ij; induction j, ij using Nat.le_induction with
    | base => simp
    | succ j ij ih => intro h; exact (dn j (by omega) (by omega)).trans (ih (by omega))

private lemma zero_rigid {p : ℝ[X]} {n : ℕ} (hn : 2 ≤ n) (deg : p.natDegree < n)
    (positive : ∀ i < n, 0 ≤ p.coeff i) (uni : IsUnimodal p.coeff (n - 1)) {x : ℝ} (pos : 0 < x)
    (cut : x ≤ 2 * π / n) (h : p.eval₂ ofRealHom (wave x) = 0) :
    (∀ i < n, p.coeff i = p.coeff 0) ∧ (x < 2 * π / n → p = 0) := by
  obtain ⟨u, hu, up, dn⟩ := monotone_arms hn uni
  have scalar : score p.coeff (wt n u x) n = 0 := by
    have e := congrArg (fun z : ℂ ↦ (wave (-center n u x) * z).re) h
    rw [eval₂_eq_sum_range' _ deg, mul_sum] at e
    simp only [ofRealHom_eq_coe, re_sum, mul_zero, zero_re] at e
    convert e using 1; apply sum_congr rfl; intro i _
    change _ = (_ * ((p.coeff i : ℂ) * _)).re
    rw [mul_left_comm, Complex.re_ofReal_mul]
  obtain ⟨const, rigid⟩ := (layers hu (fun L R hl hr hR ↦
    weights hn hl hr hR pos cut) p.coeff positive up dn).2 scalar
  have h0 := const 0 (by omega)
  refine ⟨fun i hi ↦ (const i hi).trans h0.symm, ?_⟩
  intro lt; ext i; by_cases hi : i < n
  · simp [const i hi, rigid lt]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private lemma reflect (p : ℝ[X]) (x : ℝ) : p.eval₂ ofRealHom (wave (-x)) =
    (starRingEnd ℂ) (p.eval₂ ofRealHom (wave x)) := by
  have eq : wave (-x) = (starRingEnd ℂ) (wave x) := by
    simp [wave, ← Complex.exp_conj, mul_neg]
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, map_sum, eq]; simp [map_mul, map_pow]

private lemma abs_zero (p : ℝ[X]) (x : ℝ) : p.eval₂ ofRealHom (wave |x|) = 0 ↔
    p.eval₂ ofRealHom (wave x) = 0 := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, reflect]; simp

private lemma at_one_nonzero {p : ℝ[X]} {n : ℕ} (deg : p.natDegree < n) (ne : p ≠ 0)
    (nn : ∀ i < n, 0 ≤ p.coeff i) : p.eval₂ ofRealHom (wave 0) ≠ 0 := by
  have pos : 0 < p.coeff p.natDegree := (nn _ deg).lt_of_ne (leadingCoeff_ne_zero.mpr ne).symm
  have sum : 0 < ∑ i ∈ range n, p.coeff i :=
    sum_pos' (fun i hi ↦ nn i (mem_range.mp hi)) ⟨p.natDegree, mem_range.mpr deg, pos⟩
  simpa [eval₂_eq_sum_range' _ deg, wave, ← ofReal_sum] using (ofReal_ne_zero.mpr sum.ne')

/-- **Sharp zero-free unit-circle arc for unimodal coefficients.** If $n\ge2$ and a nonzero real
polynomial of degree less than $n$ has nonnegative unimodal coefficients (padded through index
$n-1$), it does not vanish at $e^{i\theta}$ for $|\theta|<2\pi/n$.

Source: D. Handelman, *Arguments of zeros of highly log concave polynomials*, Rocky Mountain
Journal of Mathematics 43 (2013), no. 1, 149–177,
[DOI](https://doi.org/10.1216/RMJ-2013-43-1-149), read in
[arXiv:1009.6022v1](https://arxiv.org/pdf/1009.6022v1), Proposition 1.7, p. 14, for
the monic implication at the positive endpoint; Handelman cites [H, Corollary 1.3] as an
equivalent result (not read separately). The open-arc exclusion is derived here. -/
theorem eval_ne_zero_of_abs_lt {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (deg : p.natDegree < n)
    (ne : p ≠ 0) (nn : ∀ i < n, 0 ≤ p.coeff i) (uni : IsUnimodal p.coeff (n - 1))
    {θ : ℝ} (angle : |θ| < 2 * π / n) : p.eval₂ ofRealHom (Complex.exp (θ * I)) ≠ 0 := by
  by_cases z : θ = 0
  · subst θ; exact at_one_nonzero deg ne nn
  · intro h; exact ne ((zero_rigid hn deg nn uni (abs_pos.mpr z) angle.le
      ((abs_zero p θ).mpr h)).2 angle)

private lemma full_vanish {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ range n, wave (2 * π / n) ^ j = 0 := by
  have pos : (0: ℝ) < n := by positivity
  have a : 0 < 2 * π / n / 2 := by positivity
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have half : 2 * π / n ≤ π := by
    apply (div_le_iff₀ pos).mpr; nlinarith [mul_le_mul_of_nonneg_left n2 pi_pos.le]
  have b : 2 * π / n / 2 < π := by linarith [pi_pos]
  have sum := progression (2 * π / n) (Real.sin_pos_of_pos_of_lt_pi a b).ne' 0 n
  simpa [show (n: ℝ) * (2 * π / n) / 2 = π by field_simp] using sum

/-- **Endpoint equality for the unimodal zero-free arc.** Let $n\ge2$ and let a nonzero real
polynomial of degree less than $n$ have nonnegative unimodal coefficients through index $n-1$.
It vanishes at $e^{i\theta}$ with $|\theta|=2\pi/n$
if and only if it equals $c(1+X+\cdots+X^{n-1})$ for some $c>0$.

Source: D. Handelman, *Arguments of zeros of highly log concave polynomials*, Rocky Mountain
Journal of Mathematics 43 (2013), no. 1, 149–177,
[DOI](https://doi.org/10.1216/RMJ-2013-43-1-149), read in
[arXiv:1009.6022v1](https://arxiv.org/pdf/1009.6022v1), Proposition 1.7, p. 14. It states
the monic implication at $e^{2\pi i/n}$, citing [H, Corollary 1.3] as an equivalent result
(not read separately). The nonmonic characterization at both endpoints is derived here. -/
theorem eval_eq_zero_at_endpoint_iff {n : ℕ} (hn : 2 ≤ n) {p : ℝ[X]} (deg : p.natDegree < n)
    (ne : p ≠ 0) (nn : ∀ i < n, 0 ≤ p.coeff i) (uni : IsUnimodal p.coeff (n - 1))
    {θ : ℝ} (angle : |θ| = 2 * π / n) : p.eval₂ ofRealHom (Complex.exp (θ * I)) = 0 ↔
      ∃ c : ℝ, 0 < c ∧ p = C c * ∑ j ∈ range n, X ^ j := by
  rw [← abs_zero p θ, angle]; constructor
  · intro h
    have const := (zero_rigid hn deg nn uni (by positivity) le_rfl h).1
    have pos : 0 < p.coeff p.natDegree := (nn _ deg).lt_of_ne (leadingCoeff_ne_zero.mpr ne).symm
    rw [const _ deg] at pos; refine ⟨p.coeff 0, pos, ?_⟩; ext i
    by_cases hi : i < n
    · simp [coeff_C_mul, coeff_X_pow, hi, const i hi]
    · simp [coeff_C_mul, coeff_X_pow, hi,
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
  · rintro ⟨c, _, rfl⟩
    simp [eval₂_mul, eval₂_finsetSum, eval₂_pow, full_vanish hn]

end Polynomial.UnimodalArc
