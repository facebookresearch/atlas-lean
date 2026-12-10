/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# A nonrealizable admissible pair in degree nine

Cheriha, Gati and Kostov, *A non-realization theorem in the context of Descartes' rule of signs*,
Annual of Sofia University, Fac. Math. Inform. 106 (2019), 25–51, Theorem 1(1),
https://arxiv.org/abs/1911.12255v1.

The proof here uses the symmetry under reversal and negation of the degree-nine pattern.
After factoring off the six negative roots, write the normalized cubic as
`x³ - A x² + B x - D`. The coefficient signs and two elementary symmetric inequalities
on the six negative-root magnitudes give `4 B < A²`. Applying the same argument to the
reciprocal polynomial gives `4 A D < B²`. These bounds force successive opposite signs
at `0`, `2 D / B`, and `A / 2`, giving at least two distinct positive roots.

The sign-pattern and realizability definitions are moved from
`WantedExt/Algebra/DescartesSignPatternRealizabilityAMR21Problem0012Wanted.lean`.
Source: B. Shapiro, *Problems around polynomials: the good, the bad and the ugly...*, Arnold
Math. J. 1 (2015), Conjecture 7 (J. Forsgård, V. Kostov, B. Shapiro),
https://arxiv.org/abs/1503.05295.
UnsolvedMath record UM-02200012 (`AMR-021-0012`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
The realization predicate uses simple real roots, as in Cheriha–Gati–Kostov, not the
counting-with-multiplicity convention in Shapiro's list and Forsgård–Kostov–Shapiro.
-/

namespace MathlibExt.Algebra.DescartesNonrealization

open Polynomial

@[expose] public section

/-- The number `c` of sign changes of a sign pattern `σ₀, …, σ_d` (`true` = `+`). -/
def signChanges {d : ℕ} (σ : Fin (d + 1) → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin d => σ k.castSucc ≠ σ k.succ).card

/-- `(pos, neg)` is admissible for `σ`: with `c` sign changes and `p = d - c` sign preservations,
`pos ≤ c`, `pos ≡ c (mod 2)`, `neg ≤ p` and `neg ≡ p (mod 2)`. -/
def IsAdmissible {d : ℕ} (σ : Fin (d + 1) → Bool) (pos neg : ℕ) : Prop :=
  pos ≤ signChanges σ ∧ pos % 2 = signChanges σ % 2 ∧
    neg ≤ d - signChanges σ ∧ neg % 2 = (d - signChanges σ) % 2

open Classical in
/-- `(pos, neg)` is realizable for `σ` (Cheriha–Gati–Kostov): some real polynomial of degree `d`
whose coefficient of `xᵏ` is nonzero with sign `σ k` has exactly `pos` positive and `neg` negative
roots, all of them simple. -/
def IsRealizable {d : ℕ} (σ : Fin (d + 1) → Bool) (pos neg : ℕ) : Prop :=
  ∃ q : Polynomial ℝ, q.natDegree = d ∧
    (∀ k : Fin (d + 1), q.coeff k ≠ 0 ∧ (0 < q.coeff k ↔ σ k = true)) ∧ q.roots.Nodup ∧
    (q.roots.filter fun x => 0 < x).card = pos ∧ (q.roots.filter fun x => x < 0).card = neg

/-- Conjecture 7 of Shapiro's list (Forsgård–Kostov–Shapiro), in the simple-real-root convention:
for every sign pattern `σ`, every admissible pair `(pos, neg)` with `pos > 0` and `neg > 0`
is realizable. -/
def mixedAdmissiblePairsRealizable : Prop :=
  ∀ (d : ℕ) (σ : Fin (d + 1) → Bool) (pos neg : ℕ), 0 < pos → 0 < neg →
    IsAdmissible σ pos neg → IsRealizable σ pos neg

/-- Cheriha–Gati–Kostov's degree-nine sign pattern `(+,-,-,-,-,+,+,+,+,-)`, displayed
leading coefficient first. The function is indexed instead by the ascending exponent. -/
def degreeNinePattern (k : Fin (9 + 1)) : Bool :=
  decide ((1 ≤ k.val ∧ k.val ≤ 4) ∨ k.val = 9)

end

/-- The degree-nine pattern has Descartes pair `(3, 6)`. -/
public theorem degreeNinePattern_descartesPair :
    (signChanges degreeNinePattern, 9 - signChanges degreeNinePattern) = (3, 6) := by
  unfold signChanges degreeNinePattern
  decide +kernel

/-- The mixed pair `(1, 6)` is admissible for the degree-nine pattern. -/
public theorem degreeNinePattern_admissible : IsAdmissible degreeNinePattern 1 6 := by
  have hc : signChanges degreeNinePattern = 3 := congrArg Prod.fst degreeNinePattern_descartesPair
  simp [IsAdmissible, hc]

private noncomputable def linearProduct : List ℝ → ℝ[X]
  | [] => 1
  | u :: us => (X + C u) * linearProduct us

private theorem linearProduct_monic (us : List ℝ) : (linearProduct us).Monic := by
  induction us with
  | nil => exact monic_one
  | cons u us ih => exact (monic_X_add_C u).mul ih

private theorem linearProduct_natDegree (us : List ℝ) :
    (linearProduct us).natDegree = us.length := by
  induction us with
  | nil => simp [linearProduct]
  | cons u us ih =>
    simp [linearProduct, (monic_X_add_C u).natDegree_mul (linearProduct_monic us), ih, Nat.add_comm]

private theorem coeff_linearProduct_zero (u : ℝ) (us : List ℝ) :
    (linearProduct (u :: us)).coeff 0 = u * (linearProduct us).coeff 0 := by
  simp [linearProduct, add_mul]

private theorem coeff_linearProduct_succ (u : ℝ) (us : List ℝ) (k : ℕ) :
    (linearProduct (u :: us)).coeff (k + 1) =
      (linearProduct us).coeff k + u * (linearProduct us).coeff (k + 1) := by
  simp [linearProduct, add_mul, coeff_C_mul, coeff_X_mul]

-- A direct coefficient recurrence for evaluating the two finite certificates below.
private noncomputable def linearCoeff : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _ + 1 => 0
  | u :: us, 0 => u * linearCoeff us 0
  | u :: us, k + 1 => linearCoeff us k + u * linearCoeff us (k + 1)

private theorem linearProduct_coeff (us : List ℝ) (k : ℕ) :
    (linearProduct us).coeff k = linearCoeff us k := by
  induction us generalizing k with
  | nil => cases k <;> simp [linearProduct, linearCoeff, coeff_one]
  | cons u us ih =>
    cases k with
    | zero => rw [coeff_linearProduct_zero, ih, linearCoeff]
    | succ k => rw [coeff_linearProduct_succ, ih k, ih (k + 1), linearCoeff]

private theorem linearProduct_coeff_pos {us : List ℝ} (hu : ∀ r ∈ us, 0 < r) {k : ℕ}
    (hk : k ≤ us.length) : 0 < (linearProduct us).coeff k := by
  induction us generalizing k with
  | nil =>
    obtain rfl : k = 0 := by simpa using hk
    simp [linearProduct]
  | cons u us ih =>
    have hu₀ : 0 < u := hu _ (by simp)
    have hu₁ : ∀ r ∈ us, 0 < r := fun r hr => hu r (by simp [hr])
    cases k with
    | zero =>
      rw [coeff_linearProduct_zero]
      exact mul_pos hu₀ (ih hu₁ (Nat.zero_le _))
    | succ k =>
      rw [coeff_linearProduct_succ]
      have hk' : k ≤ us.length := by simpa using hk
      apply add_pos_of_pos_of_nonneg (ih hu₁ hk')
      apply mul_nonneg hu₀.le
      by_cases hs : k + 1 ≤ us.length
      · exact (ih hu₁ hs).le
      · rw [coeff_eq_zero_of_natDegree_lt (by simpa [linearProduct_natDegree] using hs)]

-- For each of the twenty triples, the fourth argument is the product of the other roots.
private noncomputable def sumOverTriples (f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (a b c d e g : ℝ) : ℝ :=
  f a b c (d * e * g) + f a b d (c * e * g) + f a b e (c * d * g) + f a b g (c * d * e) +
  f a c d (b * e * g) + f a c e (b * d * g) + f a c g (b * d * e) +
  f a d e (b * c * g) + f a d g (b * c * e) + f a e g (b * c * d) +
  f b c d (a * e * g) + f b c e (a * d * g) + f b c g (a * d * e) +
  f b d e (a * c * g) + f b d g (a * c * e) + f b e g (a * c * d) +
  f c d e (a * b * g) + f c d g (a * b * e) + f c e g (a * b * d) + f d e g (a * b * c)

private theorem linearProduct_coeff_bounds (us : List ℝ) (hlen : us.length = 6)
    (hu : ∀ r ∈ us, 0 < r) :
    9 * (linearProduct us).coeff 3 ≤ 2 * (linearProduct us).coeff 5 * (linearProduct us).coeff 4 ∧
    15 * (linearProduct us).coeff 5 * (linearProduct us).coeff 0 ≤
      (linearProduct us).coeff 4 * (linearProduct us).coeff 1 := by
  obtain ⟨a, as, rfl, h_as⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨b, bs, rfl, h_bs⟩ := List.length_eq_succ_iff.mp h_as
  obtain ⟨c, cs, rfl, h_cs⟩ := List.length_eq_succ_iff.mp h_bs
  obtain ⟨d, ds, rfl, h_ds⟩ := List.length_eq_succ_iff.mp h_cs
  obtain ⟨e, es, rfl, h_es⟩ := List.length_eq_succ_iff.mp h_ds
  obtain ⟨g, gs, rfl, h_gs⟩ := List.length_eq_succ_iff.mp h_es
  obtain rfl : gs = [] := List.length_eq_zero_iff.mp h_gs
  have ha := hu a (by simp)
  have hb := hu b (by simp)
  have hc := hu c (by simp)
  have hd := hu d (by simp)
  have he := hu e (by simp)
  have hg := hu g (by simp)
  let F := linearProduct [a, b, c, d, e, g]
  -- Expand the differences as sums of squares, with nonnegative factors.
  let s := sumOverTriples (fun x y z _ => x * (y - z) ^ 2 + y * (x - z) ^ 2 + z * (x - y) ^ 2)
    a b c d e g
  let t := sumOverTriples (fun x y z w =>
    w * ((x * y - x * z) ^ 2 + (x * y - y * z) ^ 2 + (x * z - y * z) ^ 2)) a b c d e g
  have hs : 0 ≤ s := by dsimp [s, sumOverTriples]; positivity
  have ht : 0 ≤ t := by dsimp [t, sumOverTriples]; positivity
  have h₁ : 2 * (2 * F.coeff 5 * F.coeff 4 - 9 * F.coeff 3) = s := by
    simp only [F, s, sumOverTriples, linearProduct_coeff, linearCoeff,
      add_zero, mul_zero, mul_one]
    ring
  have h₂ : 2 * (F.coeff 4 * F.coeff 1 - 15 * F.coeff 5 * F.coeff 0) = t := by
    simp only [F, t, sumOverTriples, linearProduct_coeff, linearCoeff,
      add_zero, mul_zero, mul_one]
    ring
  exact ⟨by linarith only [h₁, hs], by linarith only [h₂, ht]⟩

private theorem linearProduct_reflect (us : List ℝ) (hu : ∀ r ∈ us, 0 < r) :
    (linearProduct us).reflect us.length = C us.prod * linearProduct (us.map (·⁻¹)) := by
  induction us with
  | nil => simp [linearProduct]
  | cons u us ih =>
    have hu₀ : 0 < u := hu u (by simp)
    have hlinear : reflect 1 (X + C u) = C u * (X + C u⁻¹) := by
      simp [reflect_add, mul_add, ← C_mul, hu₀.ne', add_comm]
    simp only [List.length_cons, List.prod_cons, List.map_cons, linearProduct]
    rw [Nat.add_comm us.length 1, reflect_mul (X + C u) (linearProduct us)
      (natDegree_X_add_C u).le (linearProduct_natDegree us).le, hlinear,
      ih (fun r hr => hu r (by simp [hr])), C_mul]
    ac_rfl

private noncomputable def cubic (A B D : ℝ) : ℝ[X] :=
  X ^ 3 + C (-A) * X ^ 2 + C B * X + C (-D)

private theorem cubic_natDegree (A B D : ℝ) : (cubic A B D).natDegree = 3 := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    simp only [cubic, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      h0, h1, h2, h3, ite_false, zero_add]
  · apply le_natDegree_of_ne_zero
    norm_num [cubic, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X]

private theorem cubic_reflect (A B D : ℝ) (hD : 0 < D) :
    (cubic A B D).reflect 3 = C (-D) * cubic (B / D) (A / D) (1 / D) := by
  ext n
  by_cases hn : n ≤ 3
  · rw [coeff_reflect, revAt_le hn, coeff_C_mul]
    interval_cases n <;>
      norm_num [cubic, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X] <;>
      field_simp [hD.ne']
  · rw [coeff_reflect, revAt_eq_self_of_lt (lt_of_not_ge hn), coeff_C_mul]
    rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt, mul_zero] <;>
      simpa [cubic_natDegree] using hn

private theorem coeff_linearProduct_mul_cubic (us : List ℝ) (A B D : ℝ) :
    linearProduct us * cubic A B D = linearProduct us * X ^ 3 +
      C (-A) * linearProduct us * X ^ 2 + C B * linearProduct us * X +
      C (-D) * linearProduct us := by
  unfold cubic
  ring

private theorem cubic_bound (us : List ℝ) (hlen : us.length = 6) (hu : ∀ r ∈ us, 0 < r)
    (A B D : ℝ) (h0 : (linearProduct us * cubic A B D).coeff 0 < 0)
    (h1 : 0 < (linearProduct us * cubic A B D).coeff 1)
    (h5 : (linearProduct us * cubic A B D).coeff 5 < 0)
    (h8 : (linearProduct us * cubic A B D).coeff 8 < 0) :
    0 < A ∧ 0 < B ∧ 0 < D ∧ 4 * B < A ^ 2 := by
  let F := linearProduct us
  have hF : F.natDegree = 6 := (linearProduct_natDegree us).trans hlen
  have hF6 : F.coeff 6 = 1 := by
    rw [← hF, ← leadingCoeff]
    exact (linearProduct_monic us).leadingCoeff
  have hF7 : F.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hF]; decide)
  have hF8 : F.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hF]; decide)
  have hp (k : ℕ) (hk : k ≤ 6) : 0 < F.coeff k :=
    linearProduct_coeff_pos hu (by rwa [hlen])
  simp only [coeff_linearProduct_mul_cubic, coeff_add, coeff_mul_X_pow', coeff_C_mul,
    coeff_mul_X_zero, coeff_mul_X] at h0 h1 h5 h8
  norm_num at h0 h1 h5 h8
  rw [← show F = linearProduct us from rfl, hF6, hF7, hF8] at h8
  have hA : 0 < A := (hp 5 (by decide)).trans (by linarith only [h8])
  have hD : 0 < D := pos_of_mul_pos_left h0 (hp 0 (by decide)).le
  have hB : 0 < B := by
    by_contra! h
    have hneg := mul_nonpos_of_nonpos_of_nonneg h (hp 0 (by decide)).le
    have hpos := mul_pos hD (hp 1 (by decide))
    linarith only [hneg, hpos, h1]
  refine ⟨hA, hB, hD, ?_⟩
  obtain ⟨hs, ht⟩ := linearProduct_coeff_bounds us hlen hu
  change 9 * F.coeff 3 ≤ 2 * F.coeff 5 * F.coeff 4 at hs
  change 15 * F.coeff 5 * F.coeff 0 ≤ F.coeff 4 * F.coeff 1 at ht
  have hDT : 9 * (D * F.coeff 5) < B * F.coeff 4 := by
    have h₁ := mul_le_mul_of_nonneg_left ht hD.le
    have h₂ := mul_lt_mul_of_pos_right h1 (hp 4 (by decide))
    have h₃ : 0 ≤ D * F.coeff 5 * F.coeff 0 :=
      mul_nonneg (mul_nonneg hD.le (hp 5 (by decide)).le) (hp 0 (by decide)).le
    have h : (9 * (D * F.coeff 5)) * F.coeff 0 < (B * F.coeff 4) * F.coeff 0 := by
      nlinarith only [h₁, h₂, h₃]
    exact lt_of_mul_lt_mul_right h (hp 0 (by decide)).le
  have h₁ : 8 * (B * F.coeff 4) < 9 * (A * F.coeff 3) := by
    nlinarith only [h5, hDT, hp 2 (by decide)]
  have h₂ := mul_le_mul_of_nonneg_left hs hA.le
  have h₃ : 4 * B < A * F.coeff 5 := by
    have h : (4 * B) * F.coeff 4 < (A * F.coeff 5) * F.coeff 4 := by
      nlinarith only [h₁, h₂]
    exact lt_of_mul_lt_mul_right h (hp 4 (by decide)).le
  have h₄ : F.coeff 5 < A := by linarith only [h8]
  exact h₃.trans (by simpa [pow_two] using mul_lt_mul_of_pos_left h₄ hA)

private theorem cubic_two_positive_roots (A B D : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hD : 0 < D) (h₁ : 4 * B < A ^ 2) (h₂ : 4 * A * D < B ^ 2) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ (cubic A B D).IsRoot x ∧ (cubic A B D).IsRoot y := by
  let q := cubic A B D
  let a := 2 * D / B
  let b := A / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by
    have hAB : (4 * D) * A < (A * B) * A := by
      nlinarith only [h₂, mul_lt_mul_of_pos_right h₁ hB, sq_nonneg B]
    have h := lt_of_mul_lt_mul_right hAB hA.le
    dsimp [a, b]
    apply (div_lt_iff₀ hB).mpr
    linarith only [h]
  have hzero : q.eval 0 < 0 := by simp [q, cubic, hD]
  have hqa : 0 < q.eval a := by
    have habs : 0 < B ^ 2 - 4 * A * D := sub_pos.mpr h₂
    have hval : q.eval a = a ^ 3 + D * (B ^ 2 - 4 * A * D) / B ^ 2 := by
      simp [q, cubic, a]
      field_simp [hB.ne']
      ring
    rw [hval]
    positivity
  have hqb : q.eval b < 0 := by
    have hs : 0 < A ^ 2 - 4 * B := sub_pos.mpr h₁
    simp [q, cubic, b]
    nlinarith only [hD, mul_pos hA hs]
  obtain ⟨x, hx, hxq⟩ := intermediate_value_Ioo ha.le q.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (q.eval 0) (q.eval a) from ⟨hzero, hqa⟩)
  obtain ⟨y, hy, hyq⟩ := intermediate_value_Ioo' hab.le q.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (q.eval b) (q.eval a) from ⟨hqb, hqa⟩)
  exact ⟨x, y, hx.1, hx.2.trans hy.1, hxq, hyq⟩

private theorem two_positive_roots_of_factorization (us : List ℝ) (hlen : us.length = 6)
    (hu : ∀ r ∈ us, 0 < r) (A B D : ℝ)
    (h0 : (linearProduct us * cubic A B D).coeff 0 < 0)
    (h1 : 0 < (linearProduct us * cubic A B D).coeff 1)
    (h4 : 0 < (linearProduct us * cubic A B D).coeff 4)
    (h5 : (linearProduct us * cubic A B D).coeff 5 < 0)
    (h8 : (linearProduct us * cubic A B D).coeff 8 < 0) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ (cubic A B D).IsRoot x ∧ (cubic A B D).IsRoot y := by
  obtain ⟨hA, hB, hD, hsmall⟩ := cubic_bound us hlen hu A B D h0 h1 h5 h8
  let p := linearProduct us * cubic A B D
  let v := us.map (·⁻¹)
  let q := linearProduct v * cubic (B / D) (A / D) (1 / D)
  have hv : ∀ r ∈ v, 0 < r := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact inv_pos.mpr (hu _ hs)
  have hprod : 0 < us.prod := List.prod_pos hu
  have heq : p.reflect 9 = C (us.prod * -D) * q := by
    change (linearProduct us * cubic A B D).reflect (6 + 3) = _
    have hdeg : (linearProduct us).natDegree = 6 := (linearProduct_natDegree us).trans hlen
    rw [reflect_mul (linearProduct us) (cubic A B D) hdeg.le (cubic_natDegree A B D).le,
      ← hlen, linearProduct_reflect us hu, cubic_reflect A B D hD, C_mul]
    dsimp [q, v]
    ac_rfl
  have hf (k : ℕ) (hk : k ≤ 9) : p.coeff (9 - k) = (us.prod * -D) * q.coeff k := by
    rw [← revAt_le hk, ← coeff_reflect, heq, coeff_C_mul]
  have hscalar : us.prod * -D < 0 := mul_neg_of_pos_of_neg hprod (neg_neg_of_pos hD)
  have hq0 : q.coeff 0 < 0 := by
    apply neg_of_mul_pos_right _ hscalar.le
    rw [← hf 0 (by decide)]
    change 0 < (linearProduct us * cubic A B D).coeff 9
    have hne : cubic A B D ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < (cubic A B D).natDegree by rw [cubic_natDegree]; decide)
    have hdeg : (linearProduct us * cubic A B D).natDegree = 9 := by
      rw [(linearProduct_monic us).natDegree_mul' hne, linearProduct_natDegree, hlen,
        cubic_natDegree]
    rw [← hdeg, ← leadingCoeff, leadingCoeff_mul, (linearProduct_monic us).leadingCoeff,
      one_mul, leadingCoeff, cubic_natDegree]
    norm_num [cubic, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X]
  have hq1 : 0 < q.coeff 1 := by
    apply pos_of_mul_neg_right _ hscalar.le
    rw [← hf 1 (by decide)]
    exact h8
  have hq5 : q.coeff 5 < 0 := by
    apply neg_of_mul_pos_right _ hscalar.le
    rw [← hf 5 (by decide)]
    exact h4
  have hq8 : q.coeff 8 < 0 := by
    apply neg_of_mul_pos_right _ hscalar.le
    rw [← hf 8 (by decide)]
    exact h1
  obtain ⟨_, _, _, hrev⟩ := cubic_bound v (by simpa [v] using hlen) hv _ _ _ hq0 hq1 hq5 hq8
  have hsmall' : 4 * A * D < B ^ 2 := by
    have h := mul_lt_mul_of_pos_right hrev (show 0 < D ^ 2 by positivity)
    have e₁ : 4 * (A / D) * D ^ 2 = 4 * A * D := by field_simp [hD.ne']
    have e₂ : (B / D) ^ 2 * D ^ 2 = B ^ 2 := by field_simp [hD.ne']
    rwa [e₁, e₂] at h
  exact cubic_two_positive_roots A B D hA hB hD hsmall hsmall'

private theorem cubic_of_natDegree_three (q : ℝ[X]) (hq : q.natDegree = 3)
    (hl : 0 < q.leadingCoeff) :
    ∃ A B D : ℝ, q = C q.leadingCoeff * cubic A B D := by
  let l := q.leadingCoeff
  have hl' : l ≠ 0 := hl.ne'
  have hc : q.coeff 3 = l := by
    change q.coeff 3 = q.coeff q.natDegree
    rw [hq]
  refine ⟨-q.coeff 2 / l, q.coeff 1 / l, -q.coeff 0 / l, ?_⟩
  change q = C l * _
  ext n
  by_cases hn : n ≤ 3
  · interval_cases n <;>
      norm_num [cubic, coeff_C_mul, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, hc] <;>
      field_simp [hl']
  · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt, mul_zero]
    · rwa [cubic_natDegree, ← Nat.not_le]
    · rwa [hq, ← Nat.not_le]

/-- **Cheriha–Gati–Kostov, Theorem 1(1).** No degree-nine real polynomial with coefficient
signs `(+,-,-,-,-,+,+,+,+,-)` (leading coefficient first) has exactly one positive and six
negative real roots, all simple. -/
public theorem degreeNinePattern_nonrealizable : ¬ IsRealizable degreeNinePattern 1 6 := by
  classical
  rintro ⟨p, hdeg, hsign, _, hpos, hneg⟩
  have hleading : 0 < p.leadingCoeff := by
    rw [leadingCoeff, hdeg]
    exact (hsign 9).2.mpr (by decide)
  have hsignPos (k : Fin (9 + 1)) (hk : degreeNinePattern k = true) : 0 < p.coeff k :=
    (hsign k).2.mpr hk
  have hsignNeg (k : Fin (9 + 1)) (hk : degreeNinePattern k = false) : p.coeff k < 0 := by
    rcases hsign k with ⟨hn, hs⟩
    exact lt_of_le_of_ne (le_of_not_gt (by simpa [hk] using hs)) hn
  let rs := p.roots.filter (· < 0)
  let us := rs.toList.map (- ·)
  have hlen : us.length = 6 := by simpa [us, rs] using hneg
  have hu : ∀ r ∈ us, 0 < r := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have hmem : s ∈ p.roots.filter (· < 0) := Multiset.mem_toList.mp hs
    exact neg_pos.mpr (Multiset.mem_filter.mp hmem).2
  have hf : linearProduct us = (rs.map fun a => X - C a).prod := by
    have hlist (xs : List ℝ) : linearProduct (xs.map (- ·)) = (xs.map (fun a => X - C a)).prod := by
      induction xs with
      | nil => simp [linearProduct]
      | cons a xs ih => simp [linearProduct, ih, sub_eq_add_neg]
    change linearProduct (rs.toList.map (- ·)) = _
    rw [hlist, ← Multiset.coe_toList rs]
    simp
  have hp : p ≠ 0 := leadingCoeff_ne_zero.mp hleading.ne'
  obtain ⟨q, hpq⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp rs).2
    (Multiset.filter_le _ _)
  rw [← hf] at hpq
  have hq : q ≠ 0 := by rintro rfl; simp [hp] at hpq
  have hqdeg : q.natDegree = 3 := by
    have hd := congrArg natDegree hpq
    rw [(linearProduct_monic us).natDegree_mul' hq, linearProduct_natDegree, hlen, hdeg] at hd
    omega
  have hl : 0 < q.leadingCoeff := by
    simpa [hpq, leadingCoeff_mul, (linearProduct_monic us).leadingCoeff] using hleading
  obtain ⟨A, B, D, he⟩ := cubic_of_natDegree_three q hqdeg hl
  have hfactor : p = C q.leadingCoeff * (linearProduct us * cubic A B D) := by
    calc
      p = linearProduct us * q := hpq
      _ = linearProduct us * (C q.leadingCoeff * cubic A B D) := congrArg _ he
      _ = _ := by ac_rfl
  have hpos' (k : ℕ) (hk : 0 < p.coeff k) : 0 < (linearProduct us * cubic A B D).coeff k := by
    rw [hfactor, coeff_C_mul] at hk
    exact pos_of_mul_pos_right hk hl.le
  have hneg' (k : ℕ) (hk : p.coeff k < 0) : (linearProduct us * cubic A B D).coeff k < 0 := by
    rw [hfactor, coeff_C_mul] at hk
    exact neg_of_mul_neg_right hk hl.le
  obtain ⟨x, y, hx, hxy, hxq, hyq⟩ := two_positive_roots_of_factorization us hlen hu A B D
    (hneg' 0 (hsignNeg 0 (by decide))) (hpos' 1 (hsignPos 1 (by decide)))
    (hpos' 4 (hsignPos 4 (by decide))) (hneg' 5 (hsignNeg 5 (by decide)))
    (hneg' 8 (hsignNeg 8 (by decide)))
  have hmem (z : ℝ) (hz : 0 < z) (hzq : (cubic A B D).IsRoot z) :
      z ∈ p.roots.filter (0 < ·) := by
    apply Multiset.mem_filter.mpr
    refine ⟨(mem_roots hp).mpr ?_, hz⟩
    have hval : (cubic A B D).eval z = 0 := hzq
    simp only [IsRoot.def, hfactor, eval_mul, hval, mul_zero]
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp hpos
  have hxz := hmem x hx hxq
  have hyz := hmem y (hx.trans hxy) hyq
  rw [hz, Multiset.mem_singleton] at hxz hyz
  exact hxy.ne (hxz.trans hyz.symm)

/-- **Negation of the mixed admissible-pairs conjecture, simple-real-root form, as a statement.**
The degree-nine pattern and admissible pair `(1, 6)` are a counterexample.

As of 7 December 2026, Conjecture 7 of Shapiro's list (Forsgård–Kostov–Shapiro) is refuted in that
form only: the Lean statement `mixedAdmissiblePairsRealizable_refuted`, in the simple-real-root
convention, is proved in this library (Lean 4, Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`, `Classical.choice`,
`Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee). Cheriha, Gati and
Kostov (Annual of Sofia University, Fac. Math. Inform. 106 (2019), 25–51,
https://doi.org/10.60063/gsu.fmi.106.25-51; abstract of arXiv:1911.12255v1) state: "for the sign
pattern $(+,-,-,-,-,+,+,+,+,-)$ and the pair $(1,6)$ there exists no polynomial with $1$ positive,
$6$ negative simple roots and a complex conjugate pairs".
-/
public theorem mixedAdmissiblePairsRealizable_refuted : ¬ mixedAdmissiblePairsRealizable := by
  intro h
  exact degreeNinePattern_nonrealizable
    (h 9 degreeNinePattern 1 6 (by decide) (by decide) degreeNinePattern_admissible)

end MathlibExt.Algebra.DescartesNonrealization
