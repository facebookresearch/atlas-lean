/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PengCentralLimitTheorem
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Peng's law of large numbers in one dimension

Finite iterations of the one-step expectation compare with quadratic bounds on the two
one-sided deviations from the mean interval. A lower bound centered at a maximizing point
is necessary: concentration near the interval alone does not identify the maximal law.
-/

namespace MathlibExt.Probability.SublinearExpectation.PengLimitTheoremsWanted

open Filter Topology Finset Set

noncomputable section

namespace MeanBounds

variable {Ω : Type*} {S : SublinearExpectationSpace Ω} {Z : Ω → ℝ}

private lemma scale_mem (hZ : Z ∈ S.H) (c : ℝ) : (fun ω ↦ c * Z ω) ∈ S.H :=
  lipschitz_comp_mem hZ (lipschitzWith_smul c)

private lemma affine_mem (hZ : Z ∈ S.H) (v t : ℝ) : (fun ω ↦ v + t * Z ω) ∈ S.H :=
  S.add_mem (S.const_mem _) (scale_mem hZ _)

private lemma shift_mem (hZ : Z ∈ S.H) (v : ℝ) : (fun ω ↦ Z ω - v) ∈ S.H := by
  simpa only [one_mul, sub_eq_add_neg, add_comm] using affine_mem hZ (-v) 1

private lemma posSquare_mem (hZ : Z ∈ S.H) : (fun ω ↦ max (Z ω) 0 ^ 2) ∈ S.H :=
  square_mem (lipschitz_comp_mem hZ (lipschitzWith_posPart (α := ℝ)))

private lemma scale_eval (hZ : Z ∈ S.H) {c : ℝ} (hc : 0 ≤ c) :
    S.E (fun ω ↦ c * Z ω) = c * S.E Z := S.pos_hom Z hZ c hc

private lemma upper_add (hZ : Z ∈ S.H) {A B : Ω → ℝ} (hA : A ∈ S.H) (hB : B ∈ S.H)
    (d : ℝ) (bound : ∀ ω, Z ω ≤ d + (A ω + B ω)) : S.E Z ≤ d + (S.E A + S.E B) := by
  have h := S.mono _ (S.add_mem (S.const_mem d) (S.add_mem hA hB)) _ hZ bound
  exact (h.trans_eq (S.expectation_const_add (S.add_mem hA hB) d)).trans
    (add_le_add le_rfl (S.subadd _ hA _ hB))

private lemma pos_estimate (u z : ℝ) :
    max (u + z) 0 ^ 2 ≤ max u 0 ^ 2 + 2 * max u 0 * z + z ^ 2 := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu]; rcases le_total 0 (u + z) with hz | hz
    · rw [max_eq_left hz]; nlinarith
    · rw [max_eq_right hz]; nlinarith [sq_nonneg (u + z)]
  · rw [max_eq_right hu]; rcases le_total 0 (u + z) with hz | hz
    · rw [max_eq_left hz]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hu (show 0 ≤ u + 2 * z by linarith)]
    · rw [max_eq_right hz]; nlinarith [sq_nonneg z]

private lemma upper_step (hZ : Z ∈ S.H) (hz : S.E Z ≤ 0) (v t : ℝ) (ht : 0 ≤ t) :
    S.E (fun ω ↦ max (v + t * Z ω) 0 ^ 2) ≤ max v 0 ^ 2 + t ^ 2 * S.E (fun ω ↦ Z ω ^ 2) := by
  let a := 2 * max v 0 * t
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have h := upper_add (posSquare_mem (affine_mem hZ v t)) (scale_mem hZ a)
    (scale_mem (square_mem hZ) (t ^ 2)) (max v 0 ^ 2) (fun ω ↦ by
      dsimp only [a]; nlinarith only [pos_estimate v (t * Z ω)])
  change S.E _ ≤ _ + (S.E (fun ω ↦ a * Z ω) + S.E (fun ω ↦ t ^ 2 * Z ω ^ 2)) at h
  rw [scale_eval hZ ha, scale_eval (square_mem hZ) (sq_nonneg t)] at h
  linarith [mul_nonpos_of_nonneg_of_nonpos ha hz]

private lemma lower_step (hZ : Z ∈ S.H) (hz : ∀ a : ℝ, 0 ≤ S.E (fun ω ↦ a * Z ω)) (v t : ℝ) :
    - (v ^ 2) - t ^ 2 * S.E (fun ω ↦ Z ω ^ 2) ≤ S.E (fun ω ↦ -(v + t * Z ω) ^ 2) := by
  let A := fun ω ↦ -(v + t * Z ω) ^ 2
  let B := fun ω ↦ t ^ 2 * Z ω ^ 2
  let a := -(2 * v * t)
  have hA : A ∈ S.H := lipschitz_comp_mem (square_mem (affine_mem hZ v t)) LipschitzWith.id.neg
  have hB : B ∈ S.H := scale_mem (square_mem hZ) _
  have eq : A + B = fun ω ↦ -(v ^ 2) + a * Z ω := by funext ω; dsimp [A, B, a]; ring
  have h := S.subadd _ hA _ hB
  rw [eq, S.expectation_const_add (scale_mem hZ a)] at h
  have eb : S.E B = t ^ 2 * S.E (fun ω ↦ Z ω ^ 2) := scale_eval (square_mem hZ) (sq_nonneg t)
  change _ ≤ S.E A; linarith [hz a]

private lemma interval_nonempty (hZ : Z ∈ S.H) : - S.E (fun ω ↦ -Z ω) ≤ S.E Z := by
  have h := S.subadd _ hZ _ (lipschitz_comp_mem hZ LipschitzWith.id.neg)
  have eq : Z + (fun ω ↦ -Z ω) = fun _ ↦ 0 := by funext ω; simp
  change S.E (Z + (fun ω ↦ -Z ω)) ≤ S.E Z + S.E (fun ω ↦ -Z ω) at h
  rw [eq, S.const] at h; linarith

private lemma support_sign (hZ : Z ∈ S.H) {c : ℝ}
    (hc : c ∈ Icc (-S.E (fun ω ↦ -Z ω)) (S.E Z)) (p : ℝ) :
    0 ≤ S.E (fun ω ↦ p * (Z ω - c)) := by
  have form : (fun ω ↦ p * (Z ω - c)) = fun ω ↦ -(p * c) + p * Z ω := by funext; ring
  rw [form, S.expectation_const_add (scale_mem hZ p)]
  rcases le_total 0 p with hp | hp
  · rw [scale_eval hZ hp]; nlinarith [mul_nonneg hp (sub_nonneg.mpr hc.2)]
  · have hn := scale_eval (lipschitz_comp_mem hZ LipschitzWith.id.neg) (neg_nonneg.mpr hp)
    change S.E (fun ω ↦ -p * (-Z ω)) = - p * S.E (fun ω ↦ -Z ω) at hn
    simp only [neg_mul_neg] at hn; rw [hn]
    nlinarith [mul_nonneg (neg_nonneg.mpr hp) (sub_nonneg.mpr hc.1)]

private def moment (S : SublinearExpectationSpace Ω) (Z : Ω → ℝ) (v : ℝ) :=
  S.E (fun ω ↦ (Z ω - v) ^ 2)

-- A quadratic penalty outside the mean interval grows by at most two centered second
-- moments times the squared step size. The endpoint shifts account for the first-order drift.
private lemma upper_iteration (hZ : Z ∈ S.H) {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    (u : ℕ → ℝ → ℝ) {K : NNReal} (hu : ∀ n, LipschitzWith K (u n))
    (step : ∀ n x, u (n + 1) x = S.E (fun ω ↦ u n (x + t * Z ω)))
    (d a b : ℝ) (ha : a = -S.E (fun ω ↦ -Z ω)) (hb : b = S.E Z)
    (base : ∀ x, u 0 x ≤ d + L * (max (x - b) 0 ^ 2 + max (a - x) 0 ^ 2)) (n : ℕ) (x : ℝ) :
    u n x ≤ d + L * (max (x + n * t * b - b) 0 ^ 2 + max (a - (x + n * t * a)) 0 ^ 2 +
      n * t ^ 2 * (moment S Z b + moment S Z a)) := by
  let B := fun ω ↦ Z ω - b
  let A := fun ω ↦ a - Z ω
  have bH : B ∈ S.H := shift_mem hZ b
  have aH : A ∈ S.H := S.add_mem (S.const_mem a) (lipschitz_comp_mem hZ LipschitzWith.id.neg)
  have eb : S.E B ≤ 0 := by
    have eq : B = fun ω ↦ -b + Z ω := by ext; dsimp [B]; ring
    rw [eq, S.expectation_const_add hZ, hb]; linarith
  have ea : S.E A ≤ 0 := by
    change S.E (fun ω ↦ a + (-Z ω)) ≤ 0
    have hneg : (fun ω ↦ -Z ω) ∈ S.H := lipschitz_comp_mem hZ LipschitzWith.id.neg
    rw [S.expectation_const_add hneg, ha]
    linarith
  let C := moment S Z b + moment S Z a
  have momA : S.E (fun ω ↦ A ω ^ 2) = moment S Z a := by
    unfold moment; congr 1; funext; dsimp [A]; ring
  induction n generalizing x with
  | zero => simpa using base x
  | succ n ih =>
    -- The excess above b is centered at the upper mean, the excess below a at the lower.
    let v := x + (n + 1 : ℕ) * t * b - b
    let w := a - (x + (n + 1 : ℕ) * t * a)
    let B' (ω : Ω) := max (v + t * B ω) 0 ^ 2
    let A' (ω : Ω) := max (w + t * A ω) 0 ^ 2
    have hB' : B' ∈ S.H := posSquare_mem (affine_mem bH v t)
    have hA' : A' ∈ S.H := posSquare_mem (affine_mem aH w t)
    have le (ω) : u n (x + t * Z ω) ≤ (d + L * (n * t ^ 2 * C)) + (L * B' ω + L * A' ω) := by
      have h := ih (x + t * Z ω)
      have e₁ : x + t * Z ω + n * t * b - b = v + t * B ω := by dsimp [v, B]; push_cast; ring
      have e₂ : a - (x + t * Z ω + n * t * a) = w + t * A ω := by dsimp [w, A]; push_cast; ring
      rw [e₁, e₂] at h; dsimp only [B', A', C]; linarith only [h]
    have h := upper_add (lipschitz_comp_mem (affine_mem hZ x t) (hu n))
      (scale_mem hB' L) (scale_mem hA' L) _ le
    rw [scale_eval hB' hL, scale_eval hA' hL] at h
    have h₁ : S.E B' ≤ max v 0 ^ 2 + t ^ 2 * moment S Z b := upper_step bH eb v t ht
    have h₂ := upper_step aH ea w t ht; rw [momA] at h₂
    change S.E A' ≤ max w 0 ^ 2 + t ^ 2 * moment S Z a at h₂
    rw [step]; change _ ≤ d + L * (max v 0 ^ 2 + max w 0 ^ 2 + ((n + 1 : ℕ) : ℝ) * t ^ 2 * C)
    push_cast; dsimp only [C] at h ⊢
    linarith only [h, mul_le_mul_of_nonneg_left h₁ hL, mul_le_mul_of_nonneg_left h₂ hL]

-- At any chosen mean c in the interval, every signed linear test of Z-c has nonnegative
-- upper expectation. The negative quadratic therefore loses only a second-order term.
private lemma lower_iteration (hZ : Z ∈ S.H) {t L : ℝ} (hL : 0 ≤ L)
    (u : ℕ → ℝ → ℝ) {K : NNReal} (hu : ∀ n, LipschitzWith K (u n))
    (step : ∀ n x, u (n + 1) x = S.E (fun ω ↦ u n (x + t * Z ω)))
    (d c : ℝ) (hc : c ∈ Icc (-S.E (fun ω ↦ -Z ω)) (S.E Z))
    (base : ∀ x, d - L * (x - c) ^ 2 ≤ u 0 x) (n : ℕ) (x : ℝ) :
    d - L * ((x + n * t * c - c) ^ 2 + n * t ^ 2 * moment S Z c) ≤ u n x := by
  let W := fun ω ↦ Z ω - c
  have hW : W ∈ S.H := shift_mem hZ c
  induction n generalizing x with
  | zero => simpa using base x
  | succ n ih =>
    let v := x + (n + 1 : ℕ) * t * c - c
    let R := fun ω ↦ -(v + t * W ω) ^ 2
    have hR : R ∈ S.H := lipschitz_comp_mem (square_mem (affine_mem hW v t)) LipschitzWith.id.neg
    let d' := d - L * n * t ^ 2 * moment S Z c
    have le (ω) : d' + L * R ω ≤ u n (x + t * Z ω) := by
      have e : x + t * Z ω + n * t * c - c = v + t * W ω := by dsimp [v, W]; push_cast; ring
      have h := ih (x + t * Z ω); rw [e] at h; dsimp only [d', R]; linarith only [h]
    have h := S.mono _ (lipschitz_comp_mem (affine_mem hZ x t) (hu n)) _ (affine_mem hR d' L) le
    change S.E (fun ω ↦ d' + L * R ω) ≤ _ at h
    rw [S.expectation_const_add (scale_mem hR L), scale_eval hR hL] at h
    have q : - (v ^ 2) - t ^ 2 * moment S Z c ≤ S.E R := lower_step hW (support_sign hZ hc) v t
    rw [step]; change d - L * (v ^ 2 + ((n + 1 : ℕ) : ℝ) * t ^ 2 * moment S Z c) ≤ _
    push_cast; dsimp only [d'] at h; linarith only [h, mul_le_mul_of_nonneg_left q hL]

private lemma young (δ : ℝ) (hδ : 0 < δ) (r : ℝ) : r ≤ δ + r ^ 2 / δ := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hδ]; nlinarith only [sq_nonneg (r - δ / 2), sq_nonneg δ]

-- Bound a Lipschitz payoff by quadratics, from above outside the interval and from below
-- around the maximizer. The parameter δ trades an additive error for the quadratic coefficient.
private lemma test_bounds {φ : ℝ → ℝ} {K : NNReal} (hφ : LipschitzWith K φ)
    {a b c : ℝ} (hab : a ≤ b) (hc : ∀ y ∈ Icc a b, φ y ≤ φ c) (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    φ c - K * δ - ((K : ℝ) / δ) * (x - c) ^ 2 ≤ φ x ∧
      φ x ≤ φ c + K * δ + ((K : ℝ) / δ) * (max (x - b) 0 ^ 2 + max (a - x) 0 ^ 2) := by
  have gap (z) : |φ x - φ z| ≤ (K : ℝ) * δ + ((K : ℝ) / δ) * (x - z) ^ 2 := by
    have h := hφ.dist_le_mul x z
    simp only [Real.dist_eq] at h
    have v := mul_le_mul_of_nonneg_left (young δ hδ |x - z|) K.2
    rw [sq_abs] at v
    calc _ ≤ (K : ℝ) * |x - z| := h
         _ ≤ (K : ℝ) * (δ + (x - z) ^ 2 / δ) := v
         _ = _ := by rw [mul_add, div_mul_eq_mul_div]; ring
  constructor
  · linarith only [(abs_le.mp (gap c)).1]
  · rcases lt_or_ge x a with h | h
    · rw [max_eq_right (by linarith : x - b ≤ 0), max_eq_left (by linarith : 0 ≤ a - x)]
      have eq : (a - x) ^ 2 = (x - a) ^ 2 := by ring
      rw [eq]; linarith only [(abs_le.mp (gap a)).2, hc a (left_mem_Icc.mpr hab)]
    · rcases lt_or_ge b x with k | k
      · rw [max_eq_left (by linarith : 0 ≤ x - b), max_eq_right (by linarith : a - x ≤ 0)]
        linarith only [(abs_le.mp (gap b)).2, hc b (right_mem_Icc.mpr hab)]
      · apply (hc x ⟨h, k⟩).trans
        exact (le_add_of_nonneg_right (mul_nonneg K.2 hδ.le)).trans
          (le_add_of_nonneg_right (mul_nonneg (div_nonneg K.2 hδ.le)
            (add_nonneg (sq_nonneg _) (sq_nonneg _))))

end MeanBounds

/-- **Peng's law of large numbers under a sublinear expectation.** Let $(Y_i)$ be real random
variables with each new increment identically distributed to the preceding one and independent
of its predecessors in Peng's sense. Let $a=-\mathbb E[-Y_0]$ and $b=\mathbb E[Y_0]$. For every
Lipschitz test function $\varphi$ on the real line, the expectation of $\varphi$ of the sample
mean converges to $\max_{a\le c\le b}\varphi(c)$. In particular, distinct upper and lower means
are allowed.

Source: S. Peng, *Nonlinear Expectations and Stochastic Calculus under Uncertainty*,
[arXiv:1002.4546v1](https://arxiv.org/pdf/1002.4546v1), Chapter II, Theorem 3.1, equation
(3.17), and Remark 3.2, pp. 25–26. This is the one-dimensional case for Lipschitz tests;
the source allows continuous tests of linear growth. -/
public theorem lln {Ω : Type*} (S : SublinearExpectationSpace Ω) (Y : ℕ → Ω → ℝ)
    (hY : ∀ i, Y i ∈ S.H)
    (hid : ∀ i, SublinearExpectationSpace.IdentDistrib S S (Y (i + 1)) (Y i))
    (hind : ∀ i, S.IndepFrom (Y (i + 1)) (fun ω (j : Fin (i + 1)) ↦ Y j ω))
    {φ : ℝ → ℝ} {K : NNReal} (hφ : LipschitzWith K φ) :
    Tendsto (fun n : ℕ ↦ S.E (fun ω ↦ φ ((∑ i ∈ range n, Y i ω) / n))) atTop
      (𝓝 (sSup (φ '' Set.Icc (-S.E (fun ω ↦ -Y 0 ω)) (S.E (Y 0))))) := by
  let a := -S.E (fun ω ↦ -Y 0 ω)
  let b := S.E (Y 0)
  have hab : a ≤ b := MeanBounds.interval_nonempty (hY 0)
  obtain ⟨c, hc, maximal⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    hφ.continuous.continuousOn
  have maxVal : IsGreatest (φ '' Icc a b) (φ c) :=
    ⟨mem_image_of_mem _ hc, fun _ ⟨y, hy, eq⟩ ↦ eq ▸ isMaxOn_iff.mp maximal y hy⟩
  change Tendsto _ atTop (𝓝 (sSup (φ '' Icc a b)))
  rw [maxVal.csSup_eq]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε / (4 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have small : (K : ℝ) * δ < ε / 2 := by
    have cancel : δ * (4 * ((K : ℝ) + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  let L := (K : ℝ) / δ
  have hL : 0 ≤ L := div_nonneg K.2 hδ.le
  let C₁ := MeanBounds.moment S (Y 0) b + MeanBounds.moment S (Y 0) a
  let C₂ := MeanBounds.moment S (Y 0) c
  obtain ⟨N₁, hi⟩ := eventually_atTop.mp
    ((tendsto_const_div_atTop_nhds_zero_nat (L * C₁)).eventually_lt_const (half_pos hε))
  obtain ⟨N₂, lo⟩ := eventually_atTop.mp
    ((tendsto_const_div_atTop_nhds_zero_nat (L * C₂)).eventually_lt_const (half_pos hε))
  refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let t := (n : ℝ)⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr hn'.le
  have nt : (n : ℝ) * t = 1 := mul_inv_cancel₀ hn'.ne'
  obtain ⟨u, base, hu, step, sum⟩ := exists_lipschitz_sum_iteration S Y hY hid hind t hφ
  have test := MeanBounds.test_bounds hφ hab (isMaxOn_iff.mp maximal) δ hδ
  have upper := MeanBounds.upper_iteration (hY 0) ht hL u hu step (φ c + K * δ) a b rfl rfl
    (fun x ↦ by rw [base]; exact (test x).2) n 0
  have lower := MeanBounds.lower_iteration (hY 0) (t := t) hL u hu step (φ c - K * δ) c hc
    (fun x ↦ by rw [base]; exact (test x).1) n 0
  simp only [nt, one_mul, zero_add, sub_self, max_self, zero_pow (by decide : 2 ≠ 0)] at upper lower
  have cancel (C : ℝ) : L * ((n : ℝ) * t ^ 2 * C) = L * C / n := by dsimp [t]; field_simp
  change u n 0 ≤ φ c + (K : ℝ) * δ + L * ((n : ℝ) * t ^ 2 * C₁) at upper
  change φ c - (K : ℝ) * δ - L * ((n : ℝ) * t ^ 2 * C₂) ≤ u n 0 at lower
  rw [cancel] at upper lower
  have he (ω) : (∑ i ∈ range n, Y i ω) / n = t * ∑ i ∈ range n, Y i ω := div_eq_inv_mul ..
  simp only [he, sum, Real.dist_eq, abs_lt]
  constructor <;> linarith only [upper, lower, small, hi n (by omega), lo n (by omega)]

end
end MathlibExt.Probability.SublinearExpectation.PengLimitTheoremsWanted
