/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.ParallelRepetition.Basic
public import CSLibExt.Complexity.Hastad.ParallelRepetition.CorrelatedSampling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-!
# Rounding the relaxation of a projection game

If a projection game has value at most `v ∈ [0, 1]`, every weighted family of fractional
assignments with total squared row mass at most `1` at each vertex has weighted collision value
at most `1 - (1 - v)² / 16`. The proof derandomizes each slice, applies a Cheeger-type
threshold rounding and combines the resulting partial assignments by correlated sampling.

Source: I. Dinur and D. Steurer, "Analytical approach to parallel repetition", arXiv:1305.1979v3
(2014; STOC 2014), Theorem 1.10, proved in §4.1 through Lemmas 4.1-4.4 (with weaker constants).
-/

@[expose] public section

open Finset

namespace Cslib.Complexity.Hastad.ParallelRepetition

/-- Pointwise Cheeger-type inequality. -/
private lemma cheeger_pt {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 < t) :
    p * q + (p * q - (p ^ 2 + q ^ 2) / 2) / (2 * t) - t * ((p ^ 2 + q ^ 2) / 2) ≤
      min (p ^ 2) (q ^ 2) := by
  wlog hpq : p ≤ q generalizing p q
  · have := this hq hp (le_of_not_ge hpq)
    rw [min_comm, mul_comm p q, add_comm (p ^ 2)]; exact this
  rw [min_eq_left (pow_le_pow_left₀ hp hpq 2)]
  have key : 0 ≤ (q - p - 2 * t * p) ^ 2 + 2 * t ^ 2 * (q ^ 2 - p ^ 2) := by
    have : 0 ≤ q ^ 2 - p ^ 2 := by nlinarith
    positivity
  have heq : p ^ 2 - (p * q + (p * q - (p ^ 2 + q ^ 2) / 2) / (2 * t) -
      t * ((p ^ 2 + q ^ 2) / 2)) = ((q - p - 2 * t * p) ^ 2 + 2 * t ^ 2 * (q ^ 2 - p ^ 2)) /
        (4 * t) := by
    field_simp; ring
  have : 0 ≤ ((q - p - 2 * t * p) ^ 2 + 2 * t ^ 2 * (q ^ 2 - p ^ 2)) / (4 * t) := by positivity
  linarith

/-- Ratio bound used after correlated sampling. -/
private lemma ratio_ge {d c : ℝ} (hd : 0 ≤ d) (hdc : d ≤ c) (hc2 : c ≤ 2 - d) :
    2 * d - 1 ≤ d / c := by
  rcases hd.eq_or_lt with h | h
  · subst h; simp
  have hc : 0 < c := lt_of_lt_of_le h hdc
  rw [le_div_iff₀ hc]
  by_cases h2 : 2 * d - 1 ≤ 0
  · nlinarith
  · push Not at h2
    nlinarith [sq_nonneg (1 - d)]

/-- Final arithmetic. -/
private lemma final_alg {P Q R v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hPR : P ≤ R) (hR : R ≤ 1)
    (hQ : ∀ t : ℝ, 0 < t → P + (P - R) / (2 * t) - t * R ≤ Q) (hQv : 2 * Q - 1 ≤ v) :
    P ≤ 1 - (1 - v) ^ 2 / 16 := by
  rcases hv1.eq_or_lt with h | h
  · subst h; norm_num; linarith
  set η := (1 - v) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η ≤ 1 / 2 := by rw [hη]; linarith
  have h1 := hQ (η / 2) (by positivity)
  have h2 : (P - R) / (2 * (η / 2)) = (P - R) / η := by ring_nf
  rw [h2] at h1
  have h3 : (P - R) / η * η = P - R := div_mul_cancel₀ _ hη0.ne'
  have h4 : P * η + (P - R) - η / 2 * R * η ≤ Q * η := by
    have := mul_le_mul_of_nonneg_right h1 hη0.le
    nlinarith [this, h3]
  have hQ' : Q ≤ 1 - η := by rw [hη]; linarith
  have h5 : P * (1 + η) ≤ 1 + η - η ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hQ' hη0.le, mul_le_mul_of_nonneg_left hR
      (by positivity : (0 : ℝ) ≤ 1 + η ^ 2 / 2)]
  have h6 : (1 - v) ^ 2 / 16 = η ^ 2 / 4 := by rw [hη]; ring
  rw [h6]
  by_contra hc
  push Not at hc
  nlinarith [mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < 1 + η), sq_nonneg η]

namespace ProjGame

variable {U V A B E : Type*} [Fintype E] [DecidableEq V] [Fintype A] [DecidableEq B] [Fintype B]
  (G : ProjGame U V A B E)

/-- Labeling read off an ordering of items: the label of the first item covering `u`. -/
private def firstLab {ι : Type*} (cov : ι → U → Prop) [∀ i, DecidablePred (cov i)] (lab : ι → U → A)
    (a0 : A) : List ι → U → A
  | [], _ => a0
  | i :: l, u => if cov i u then lab i u else firstLab cov lab a0 l u

omit [Fintype E] [DecidableEq V] [Fintype A] [Fintype B] in
private lemma hit_le_collide {ι : Type*} (cov : ι → U → Prop) [∀ i, DecidablePred (cov i)]
    (lab : ι → U → A) (a0 : A) (e1 e2 : E) (l : List ι) :
    hit (fun i => cov i (G.eu e1) ∨ cov i (G.eu e2))
      (fun i => cov i (G.eu e1) ∧ cov i (G.eu e2) ∧
        G.proj e1 (lab i (G.eu e1)) = G.proj e2 (lab i (G.eu e2))) l ≤
      G.collide (firstLab cov lab a0 l) e1 e2 := by
  induction l with
  | nil => simp only [hit]; exact G.collide_nonneg _ _ _
  | cons i l ih =>
    simp only [hit]
    by_cases hC : cov i (G.eu e1) ∨ cov i (G.eu e2)
    · rw [ite_eq_left hC]
      split_ifs with hD
      · obtain ⟨h1, h2, h3⟩ := hD
        unfold collide
        simp [firstLab, h1, h2, h3]
      · exact G.collide_nonneg _ _ _
    · rw [ite_eq_right hC]
      push Not at hC
      have : G.collide (firstLab cov lab a0 (i :: l)) e1 e2 =
          G.collide (firstLab cov lab a0 l) e1 e2 := by
        unfold collide; simp [firstLab, hC.1, hC.2]
      rw [this]; exact ih

variable {Ω : Type*} [Fintype Ω]

/-- Weighted average over symmetrized edge pairs and over `Ω`. -/
private noncomputable def avg (w : Ω → ℝ) (φ : Ω → E → E → ℝ) : ℝ :=
  ∑ e1, ∑ e2, G.symw e1 e2 * ∑ ω, w ω * φ ω e1 e2

omit [Fintype A] [DecidableEq B] [Fintype B] in
private lemma avg_mono {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {φ ψ : Ω → E → E → ℝ}
    (h : ∀ ω e1 e2, φ ω e1 e2 ≤ ψ ω e1 e2) : G.avg w φ ≤ G.avg w ψ :=
  sum_le_sum fun e1 _ => sum_le_sum fun e2 _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω e1 e2) (hw ω))
      (G.symw_nonneg e1 e2)

omit [Fintype A] [DecidableEq B] [Fintype B] in
private lemma avg_lin (w : Ω → ℝ) (a b : ℝ) (φ ψ : Ω → E → E → ℝ) :
    G.avg w (fun ω e1 e2 => a * φ ω e1 e2 + b * ψ ω e1 e2) = a * G.avg w φ + b * G.avg w ψ := by
  unfold avg
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e1 _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e2 _ => ?_
  rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  ring

omit [Fintype A] [DecidableEq B] [Fintype B] in
private lemma sum_sum_symw [Nonempty E] : ∑ e1, ∑ e2, G.symw e1 e2 = 1 := by
  simp_rw [G.sum_symw]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [DecidableEq B] [Fintype A] [Fintype B] in
private lemma avg_le_const [Nonempty E] {w : Ω → ℝ} {φ : Ω → E → E → ℝ} {K : ℝ}
    (h : ∀ e1 e2, ∑ ω, w ω * φ ω e1 e2 ≤ K) : G.avg w φ ≤ K := by
  calc G.avg w φ ≤ ∑ e1, ∑ e2, G.symw e1 e2 * K :=
        sum_le_sum fun e1 _ => sum_le_sum fun e2 _ =>
          mul_le_mul_of_nonneg_left (h e1 e2) (G.symw_nonneg e1 e2)
    _ = K := by simp_rw [← sum_mul]; rw [G.sum_sum_symw, one_mul]

private lemma sum_mul_coll_det [DecidableEq A] (w : Ω → ℝ) (α : Ω → U → ℝ) (x : Ω → U → A) :
    ∑ ω, w ω * G.coll (fun u a => if a = x ω u then α ω u else 0) =
      G.avg w (fun ω e1 e2 => α ω (G.eu e1) * α ω (G.eu e2) * G.collide (x ω) e1 e2) := by
  simp_rw [G.coll_det]
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e1 _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e2 _ => ?_
  refine sum_congr rfl fun ω _ => ?_
  ring

/-- **Rounding theorem (approximation property of the relaxation).** If a projection game has
value at most `v ∈ [0, 1]`, then every family of nonnegative weighted fractional assignments `h ω`
whose total squared row mass `∑ ω, w ω * (∑ a, h ω u a) ^ 2` is at most `1` at each vertex has
weighted collision value at most `1 - (1 - v) ^ 2 / 16`. -/
theorem sum_coll_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hval : G.ValLe v) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (h : Ω → U → A → ℝ)
    (hh : ∀ ω u a, 0 ≤ h ω u a) (hN : ∀ u, ∑ ω, w ω * (∑ a, h ω u a) ^ 2 ≤ 1) :
    ∑ ω, w ω * G.coll (h ω) ≤ 1 - (1 - v) ^ 2 / 16 := by
  classical
  have hF : 0 ≤ 1 - (1 - v) ^ 2 / 16 := by nlinarith
  rcases isEmpty_or_nonempty E with hE | hE
  · simpa [coll] using hF
  rcases isEmpty_or_nonempty A with hA | hA
  · simpa [coll, op, push] using hF
  choose x hx using fun ω => G.exists_det_ge (h ω) (hh ω)
  set α : Ω → U → ℝ := fun ω u => ∑ a, h ω u a with hαdef
  have hα0 : ∀ ω u, 0 ≤ α ω u := fun ω u => sum_nonneg fun a _ => hh ω u a
  have hNα : ∀ u, ∑ ω, w ω * α ω u ^ 2 ≤ 1 := hN
  set P := G.avg w (fun ω e1 e2 => α ω (G.eu e1) * α ω (G.eu e2) * G.collide (x ω) e1 e2)
  set R := G.avg w (fun ω e1 e2 => (α ω (G.eu e1) ^ 2 + α ω (G.eu e2) ^ 2) / 2)
  set Q := G.avg w (fun ω e1 e2 =>
    G.collide (x ω) e1 e2 * min (α ω (G.eu e1) ^ 2) (α ω (G.eu e2) ^ 2))
  have hP : ∑ ω, w ω * G.coll (h ω) ≤ P := by
    calc _ ≤ ∑ ω, w ω * G.coll (fun u a => if a = x ω u then α ω u else 0) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hx ω) (hw ω)
      _ = P := G.sum_mul_coll_det w α x
  have hPR : P ≤ R := G.avg_mono hw fun ω e1 e2 => by
    have hZ0 := G.collide_nonneg (x ω) e1 e2
    have hZ1 := G.collide_le_one (x ω) e1 e2
    have hp := hα0 ω (G.eu e1)
    have hq := hα0 ω (G.eu e2)
    nlinarith [sq_nonneg (α ω (G.eu e1) - α ω (G.eu e2)), mul_nonneg hp hq,
      mul_nonneg (mul_nonneg hp hq) (sub_nonneg.2 hZ1)]
  have hR1 : R ≤ 1 := G.avg_le_const fun e1 e2 => by
    have h1 := hNα (G.eu e1)
    have h2 := hNα (G.eu e2)
    have : ∑ ω, w ω * ((α ω (G.eu e1) ^ 2 + α ω (G.eu e2) ^ 2) / 2) =
        (∑ ω, w ω * α ω (G.eu e1) ^ 2 + ∑ ω, w ω * α ω (G.eu e2) ^ 2) / 2 := by
      rw [← sum_add_distrib, sum_div]
      exact sum_congr rfl fun ω _ => by ring
    linarith
  have hQ : ∀ t : ℝ, 0 < t → P + (P - R) / (2 * t) - t * R ≤ Q := by
    intro t ht
    have hlin : P + (P - R) / (2 * t) - t * R = G.avg w (fun ω e1 e2 =>
        (1 + 1 / (2 * t)) * (α ω (G.eu e1) * α ω (G.eu e2) * G.collide (x ω) e1 e2) +
        (-(1 / (2 * t) + t)) * ((α ω (G.eu e1) ^ 2 + α ω (G.eu e2) ^ 2) / 2)) := by
      rw [G.avg_lin]; ring
    rw [hlin]
    refine G.avg_mono hw fun ω e1 e2 => ?_
    have hc := cheeger_pt (hα0 ω (G.eu e1)) (hα0 ω (G.eu e2)) ht
    have hr : 0 ≤ (1 / (2 * t) + t) * ((α ω (G.eu e1) ^ 2 + α ω (G.eu e2) ^ 2) / 2) := by
      positivity
    unfold collide
    split_ifs
    · rw [one_mul]
      have : (1 + 1 / (2 * t)) * (α ω (G.eu e1) * α ω (G.eu e2) * 1) +
          (-(1 / (2 * t) + t)) * ((α ω (G.eu e1) ^ 2 + α ω (G.eu e2) ^ 2) / 2) =
          α ω (G.eu e1) * α ω (G.eu e2) + (α ω (G.eu e1) * α ω (G.eu e2) -
            (α ω (G.eu e1) ^ 2 + α ω (G.eu e2) ^ 2) / 2) / (2 * t) -
            t * ((α ω (G.eu e1) ^ 2 + α ω (G.eu e2) ^ 2) / 2) := by ring
      rw [this]; exact hc
    · simp only [mul_zero, zero_mul, zero_add]
      linarith
  -- correlated sampling over threshold layers
  set T : Finset ℝ := (univ ×ˢ univ : Finset (Ω × E)).image (fun q => α q.1 (G.eu q.2) ^ 2)
  have hT0 : ∀ t ∈ T, 0 ≤ t := by
    intro t ht
    obtain ⟨q, -, rfl⟩ := mem_image.1 ht
    positivity
  have hTmem : ∀ ω e, α ω (G.eu e) ^ 2 ∈ T := fun ω e =>
    mem_image.2 ⟨(ω, e), by simp, rfl⟩
  set wt : Ω × ℝ → ℝ := fun i => w i.1 * (i.2 - predIn T i.2)
  set S := (univ ×ˢ T).filter (fun i => 0 < wt i)
  have hwt0 : ∀ i ∈ univ ×ˢ T, 0 ≤ wt i := fun i hi =>
    mul_nonneg (hw _) (sub_nonneg.2 (predIn_le T (hT0 _ (mem_product.1 hi).2)))
  have hwS : ∀ (P : Ω × ℝ → Prop) [DecidablePred P], wsum wt S P =
      ∑ ω, w ω * ∑ t ∈ T, (if P (ω, t) then t - predIn T t else 0) := by
    intro P _
    unfold wsum
    rw [sum_filter_of_ne]
    · rw [sum_product]
      refine sum_congr rfl fun ω _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      split_ifs <;> simp [wt]
    · intro i hi hne
      have h0 := hwt0 i hi
      rcases h0.eq_or_lt with h' | h'
      · exfalso; apply hne; split_ifs <;> simp [← h']
      · exact h'
  let cov : Ω × ℝ → U → Prop := fun i u => i.2 ≤ α i.1 u ^ 2
  let C : E × E → Ω × ℝ → Prop := fun j i => cov i (G.eu j.1) ∨ cov i (G.eu j.2)
  let D : E × E → Ω × ℝ → Prop := fun j i => cov i (G.eu j.1) ∧ cov i (G.eu j.2) ∧
    G.proj j.1 (x i.1 (G.eu j.1)) = G.proj j.2 (x i.1 (G.eu j.2))
  obtain ⟨l, hl⟩ := exists_list_hit wt C D (fun j i hD => Or.inl hD.1) S
    (fun i hi => (mem_filter.1 hi).2) (fun j => G.symw j.1 j.2) (fun j => G.symw_nonneg _ _)
  set y := firstLab cov (fun i u => x i.1 u) (Classical.arbitrary A) l
  have hup : ∑ j : E × E, G.symw j.1 j.2 * hit (C j) (D j) l ≤ v := by
    calc _ ≤ ∑ j : E × E, G.symw j.1 j.2 * G.collide y j.1 j.2 :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (G.hit_le_collide cov (fun i u => x i.1 u) _ j.1 j.2 l) (G.symw_nonneg _ _)
      _ = G.coll (fun u a => if a = y u then 1 else 0) := by
          rw [G.coll_det, Fintype.sum_prod_type]; simp
      _ ≤ v := G.coll_delta_le hv0 hval y
  have hratio : ∀ j : E × E, 2 * (∑ ω, w ω * (G.collide (x ω) j.1 j.2 *
      min (α ω (G.eu j.1) ^ 2) (α ω (G.eu j.2) ^ 2))) - 1 ≤
        wsum wt S (D j) / wsum wt S (C j) := by
    intro j
    set A1 := fun ω => α ω (G.eu j.1) ^ 2
    set B1 := fun ω => α ω (G.eu j.2) ^ 2
    have hD : wsum wt S (D j) = ∑ ω, w ω * (G.collide (x ω) j.1 j.2 * min (A1 ω) (B1 ω)) := by
      rw [hwS]
      refine sum_congr rfl fun ω _ => ?_
      congr 1
      unfold collide
      by_cases hZ : G.proj j.1 (x ω (G.eu j.1)) = G.proj j.2 (x ω (G.eu j.2))
      · rw [ite_eq_left hZ, one_mul]
        have hmem : min (A1 ω) (B1 ω) ∈ T := by
          rcases min_choice (A1 ω) (B1 ω) with h' | h' <;> rw [h'] <;> exact hTmem _ _
        rw [← layer_sum T hT0 hmem]
        refine sum_congr rfl fun t _ => ?_
        simp only [D, cov, le_min_iff, hZ, and_true, A1, B1]
      · rw [ite_eq_right hZ, zero_mul]
        refine sum_eq_zero fun t _ => ?_
        simp [D, hZ]
    have hC : wsum wt S (C j) = ∑ ω, w ω * max (A1 ω) (B1 ω) := by
      rw [hwS]
      refine sum_congr rfl fun ω _ => ?_
      congr 1
      have hmem : max (A1 ω) (B1 ω) ∈ T := by
        rcases max_choice (A1 ω) (B1 ω) with h' | h' <;> rw [h'] <;> exact hTmem _ _
      rw [← layer_sum T hT0 hmem]
      refine sum_congr rfl fun t _ => ?_
      simp only [C, cov, le_max_iff, A1, B1]
    rw [hD, hC]
    have hA0 : ∀ ω, 0 ≤ A1 ω := fun ω => by positivity
    have hB0 : ∀ ω, 0 ≤ B1 ω := fun ω => by positivity
    have hpt1 : ∀ ω, G.collide (x ω) j.1 j.2 * min (A1 ω) (B1 ω) ≤ max (A1 ω) (B1 ω) :=
      fun ω => by
        have := G.collide_le_one (x ω) j.1 j.2
        have := G.collide_nonneg (x ω) j.1 j.2
        have : min (A1 ω) (B1 ω) ≤ max (A1 ω) (B1 ω) := min_le_max
        have : 0 ≤ min (A1 ω) (B1 ω) := le_min (hA0 ω) (hB0 ω)
        nlinarith
    have hpt2 : ∀ ω, max (A1 ω) (B1 ω) ≤
        A1 ω + B1 ω - G.collide (x ω) j.1 j.2 * min (A1 ω) (B1 ω) := fun ω => by
      have := G.collide_le_one (x ω) j.1 j.2
      have := G.collide_nonneg (x ω) j.1 j.2
      have hm : min (A1 ω) (B1 ω) + max (A1 ω) (B1 ω) = A1 ω + B1 ω := min_add_max _ _
      have : 0 ≤ min (A1 ω) (B1 ω) := le_min (hA0 ω) (hB0 ω)
      nlinarith
    apply ratio_ge
    · exact sum_nonneg fun ω _ => mul_nonneg (hw ω) (mul_nonneg (G.collide_nonneg _ _ _)
        (le_min (hA0 ω) (hB0 ω)))
    · exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt1 ω) (hw ω)
    · calc ∑ ω, w ω * max (A1 ω) (B1 ω)
          ≤ ∑ ω, w ω * (A1 ω + B1 ω - G.collide (x ω) j.1 j.2 * min (A1 ω) (B1 ω)) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt2 ω) (hw ω)
        _ = ∑ ω, w ω * A1 ω + ∑ ω, w ω * B1 ω -
              ∑ ω, w ω * (G.collide (x ω) j.1 j.2 * min (A1 ω) (B1 ω)) := by
            rw [← sum_add_distrib, ← sum_sub_distrib]
            exact sum_congr rfl fun ω _ => by ring
        _ ≤ 2 - ∑ ω, w ω * (G.collide (x ω) j.1 j.2 * min (A1 ω) (B1 ω)) := by
            have := hNα (G.eu j.1)
            have := hNα (G.eu j.2)
            linarith
  have hQv : 2 * Q - 1 ≤ v := by
    have h1 : 2 * Q - 1 = ∑ j : E × E, G.symw j.1 j.2 * (2 * (∑ ω, w ω *
        (G.collide (x ω) j.1 j.2 * min (α ω (G.eu j.1) ^ 2) (α ω (G.eu j.2) ^ 2))) - 1) := by
      rw [Fintype.sum_prod_type]
      simp only [mul_sub, mul_one]
      simp only [sum_sub_distrib, G.sum_sum_symw]
      congr 1
      simp only [Q, avg, mul_sum]
      refine sum_congr rfl fun e1 _ => sum_congr rfl fun e2 _ => sum_congr rfl fun ω _ => ?_
      ring
    rw [h1]
    calc _ ≤ ∑ j : E × E, G.symw j.1 j.2 * (wsum wt S (D j) / wsum wt S (C j)) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hratio j) (G.symw_nonneg _ _)
      _ ≤ _ := hl
      _ ≤ v := hup
  exact hP.trans (final_alg hv0 hv1 hPR hR1 hQ hQv)

end ProjGame

end Cslib.Complexity.Hastad.ParallelRepetition
