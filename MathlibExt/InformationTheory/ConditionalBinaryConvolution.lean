/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.MutualInformation
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen

/-!
# Uniform conditional entropy gain for the XOR of independent copies

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5, Lemma 16.5.11(1), pp. 331–333.
-/

namespace InformationTheory

open Real Finset Set

private noncomputable def bits (p : ℝ) := binEntropy p / log 2
private def small (p : ℝ) := min p (1 - p)
private def star (p q : ℝ) := p * (1 - q) + (1 - p) * q

private lemma bits_concave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) bits := by
  change ConcaveOn ℝ (Set.Icc 0 1) (fun p ↦ binEntropy p / log 2)
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    (strictConcave_binEntropy.concaveOn.smul (inv_nonneg.mpr (log_nonneg one_le_two)))

private lemma bits_small (p : ℝ) : bits (small p) = bits p := by
  rcases le_total p (1 - p) with h | h
  · simp only [small, min_eq_left h]
  · simp only [small, min_eq_right h, bits, binEntropy_one_sub]

private lemma bits_star_half {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : 0 ≤ q) (hhalf : q ≤ 1 / 2) :
    bits p + 2 * q * (1 - bits p) ≤ bits (star p q) := by
  have h := bits_concave.2 hp (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show 0 ≤ 1 - 2 * q by linarith) (show 0 ≤ 2 * q by positivity) (by ring)
  have hm : bits (1 / 2) = 1 := by simp [bits, one_div, (log_pos one_lt_two).ne']
  simp only [smul_eq_mul, hm, mul_one, show (1 - 2 * q) * p + (2 * q) * (1 / 2) = star p q by
    unfold star; ring] at h
  linarith

private lemma bits_star {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    bits p + 2 * small q * (1 - bits p) ≤ bits (star p q) := by
  rcases le_total q (1 - q) with h | h
  · rw [small, min_eq_left h]
    exact bits_star_half hp hq.1 (by linarith)
  · have h' := bits_star_half hp (sub_nonneg.mpr hq.2) (show 1 - q ≤ 1 / 2 by linarith)
    rw [show star p (1 - q) = 1 - star p q by unfold star; ring] at h'
    simpa only [small, min_eq_right h, bits, binEntropy_one_sub] using h'

-- A binary joint law written with real side masses w and conditional success rates t.
private lemma entropy_of_rows {α : Type*} [Fintype α] (P : PMF (α × Bool))
    (w t : α → ℝ) (hrow : ∀ a b, (P (a, b)).toReal = w a * (if b then t a else 1 - t a)) :
    finiteConditionalEntropy P = ∑ a, w a * bits (t a) := by
  have hf (a : α) : ((P.map Prod.fst) a).toReal = w a := by
    rw [PMF.toReal_map_fst_apply, Fintype.sum_bool, hrow, hrow]; simp; ring
  rw [finiteConditionalEntropy, ← sum_neg_distrib]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_bool, hrow, hrow, hf]
  by_cases hz : w a = 0
  · simp [hz]
  · simp only [ite_true, Bool.false_eq_true, ite_false, mul_div_cancel_left₀ _ hz,
      bits, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def, logb]
    ring

private def combine {α : Type*} (u : (α × Bool) × (α × Bool)) :=
  ((u.1.1, u.2.1), xor u.1.2 u.2.2)

private lemma xor_mass {α : Type*} [Finite α] (P : PMF (α × Bool)) (a b : α) (v : Bool) :
    (((prodJoint P P).map combine) ((a, b), v)).toReal =
      (P (a, true)).toReal * (P (b, !v)).toReal + (P (a, false)).toReal * (P (b, v)).toReal := by
  classical
  let := Fintype.ofFinite α
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single a]
  · rw [Fintype.sum_bool]
    have hsum (i j k l : α × Bool) : (P i * P j + P k * P l).toReal =
        (P i).toReal * (P j).toReal + (P k).toReal * (P l).toReal := by
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (P.apply_ne_top _) (P.apply_ne_top _))
        (ENNReal.mul_ne_top (P.apply_ne_top _) (P.apply_ne_top _)), ENNReal.toReal_mul,
        ENNReal.toReal_mul]
    cases v <;> simp [combine, Fintype.sum_prod_type, prodJoint_apply, Prod.mk.injEq, hsum]
  · intro j _ hj
    simp [combine, Ne.symm hj]
  · simp

universe u

/-- **Uniform conditional gain for two identical binary laws.** Fix $τ>0$. There is a $θ>0$,
independent of the finite side alphabet and of the probability law, with the following
property. Draw $(A,U)$ and $(B,V)$ independently from the same law, where $U,V$ are bits.
If $τ≤H(U\mid A)≤1-τ$, then $H(U\mid A)+θ≤H(U\mathbin{\mathrm{xor}}V\mid A,B)$.
Here both conditional entropies are in bits and null conditioning events require no
support assumption.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5, Lemma 16.5.11(1), pp. 331–334 (finite side information,
with closed bounds on the input entropy). -/
public theorem exists_conditionalEntropy_xor_iid_gain (τ : ℝ) (hτ : 0 < τ) :
    ∃ θ > (0 : ℝ), ∀ {α : Type u} [Fintype α] (P : PMF (α × Bool)),
      τ ≤ finiteConditionalEntropy P → finiteConditionalEntropy P ≤ 1 - τ →
      finiteConditionalEntropy P + θ ≤ finiteConditionalEntropy ((prodJoint P P).map
        (fun z ↦ ((z.1.1, z.2.1), xor z.1.2 z.2.2))) := by
  have hcont : Continuous bits := binEntropy_continuous.div_const _
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) τ hτ
  refine ⟨2 * δ * τ, by positivity, fun {α} _ P hlo hhi ↦ ?_⟩
  let W := P.map Prod.fst
  let w (a : α) := (W a).toReal
  let t (a : α) := (P (a, true)).toReal / w a
  have hw (a : α) : 0 ≤ w a := ENNReal.toReal_nonneg
  have hmass : ∑ a, w a = 1 := by
    simp only [w, ← ENNReal.toReal_sum fun a _ ↦ W.apply_ne_top a]
    rw [← tsum_fintype (L := .unconditional α), W.tsum_coe, ENNReal.toReal_one]
  have htotal (a : α) : (P (a, true)).toReal + (P (a, false)).toReal = w a := by
    simp only [w, W, PMF.toReal_map_fst_apply, Fintype.sum_bool]
  have hle (a : α) : (P (a, true)).toReal ≤ w a := by
    linarith [htotal a, (P (a, false)).toReal_nonneg]
  have ht (a : α) : t a ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ENNReal.toReal_nonneg (hw a),
    div_le_one_of_le₀ (hle a) (hw a)⟩
  have hrow (a : α) (v : Bool) : (P (a, v)).toReal = w a * (if v then t a else 1 - t a) := by
    have hx : (P (a, true)).toReal = w a * t a := by
      by_cases hz : w a = 0
      · have := (hle a).trans_eq hz
        simp [hz, le_antisymm this ENNReal.toReal_nonneg]
      · dsimp [t]; field_simp
    cases v <;> simp <;> linarith [htotal a, hx]
  let H := ∑ a, w a * bits (t a)
  have hH : finiteConditionalEntropy P = H := entropy_of_rows P w t hrow
  let E := ∑ a, w a * small (t a)
  have hsm (a : α) : small (t a) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min (ht a).1 (sub_nonneg.mpr (ht a).2), (min_le_left ..).trans (ht a).2⟩
  have hE₀ : 0 ≤ E := sum_nonneg fun a _ ↦ mul_nonneg (hw a) (hsm a).1
  have hj := bits_concave.le_map_sum (fun a _ ↦ hw a) hmass (fun a _ ↦ hsm a)
  simp only [smul_eq_mul, bits_small] at hj
  have hE : δ ≤ E := by
    by_contra! hlt
    have h := hnear (x := E) (by simpa [Real.dist_eq, abs_of_nonneg hE₀] using hlt)
    rw [Real.dist_eq, show bits 0 = 0 by simp [bits], sub_zero, abs_lt] at h
    exact h.2.not_ge ((hlo.trans_eq hH).trans hj)
  let J := (prodJoint P P).map combine
  have hJ : finiteConditionalEntropy J = ∑ a, ∑ b, (w a * w b) * bits (star (t a) (t b)) := by
    rw [entropy_of_rows J (fun u ↦ w u.1 * w u.2) (fun u ↦ star (t u.1) (t u.2)) ?_,
      Fintype.sum_prod_type]
    rintro ⟨a, b⟩ v
    cases v <;> simp only [J, xor_mass, hrow, Bool.not_false, Bool.not_true, ite_true,
      Bool.false_eq_true, ite_false, star] <;> ring
  have hgain : H + 2 * E * (1 - H) ≤ finiteConditionalEntropy J := by
    rw [hJ]
    calc
      _ = ∑ a, ∑ b, w a * w b * (bits (t a) + 2 * small (t b) * (1 - bits (t a))) := by
        have he (a b : α) : w a * w b * (bits (t a) + 2 * small (t b) * (1 - bits (t a))) =
            (w a * bits (t a)) * w b +
              (2 * w a - 2 * (w a * bits (t a))) * (w b * small (t b)) := by
          ring
        simp only [he, sum_add_distrib, ← mul_sum, hmass, mul_one, ← sum_mul, sum_sub_distrib,
          show (∑ a, w a * small (t a)) = E from rfl, show (∑ a, w a * bits (t a)) = H from rfl]
        ring
      _ ≤ _ := sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (bits_star (ht a) (ht b)) (mul_nonneg (hw a) (hw b))
  change finiteConditionalEntropy P + 2 * δ * τ ≤ finiteConditionalEntropy J
  rw [hH] at hhi ⊢
  exact (add_le_add_right (mul_le_mul (by linarith : 2 * δ ≤ 2 * E) (by linarith : τ ≤ 1 - H)
    hτ.le (by positivity)) _).trans hgain

end InformationTheory
