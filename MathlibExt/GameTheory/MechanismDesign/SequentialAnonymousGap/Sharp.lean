/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Theorem
public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.LowerBound
public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Laws
import MathlibExt.GameTheory.MechanismDesign.JQContinuumEstimates

@[expose] public section

/-!
# Theorem 1: the supremum of `SPM / AP` over independent regular buyers is `C*`

Jin, Lu, Tang and Xiao, *Tight revenue gaps among simple mechanisms*, Theorem 1.

* `seqRevenue_le_cStar_mul` (upper bound) is in `Theorem.lean`.
* `exists_regular_family`: for every `ε > 0` a finite family of independent regular buyers
  (one limiting triangular law `TRI(∞)`, finitely many triangular laws and one deterministic
  value `1`) has best anonymous revenue exactly `1` over nonnegative prices and a sequential
  posted-price mechanism whose revenue formula `seqRevenue` is at least `C* - ε`. The `TRI(∞)`
  buyer is offered the finite price `N`; no buyer has infinite value. Whether some finite
  family attains `C*` exactly is not claimed.
* `isLUB_sequentialAnonymousRatios`: the set of ratios is bounded by `C*` with supremum `C*`.

All revenues here are the formulas `seqRevenue` and `anonymousRevenue`; their identity with the
expected receipts of the library mechanisms is proved in a later companion module on the
library benchmarks.
-/

open MeasureTheory Set Filter Real Topology

namespace MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
  (neg_log_le_inv Q_pos)

/-! ### Choice of the grid -/

lemma excess_add_survProd : ∀ l : List (ℝ × ℝ),
    seqRevenueList l + survProd l = 1 + excess l := by
  intro l
  induction l with
  | nil => simp [seqRevenueList, survProd, excess]
  | cons a l ih =>
    simp only [seqRevenueList, survProd, excess, List.map_cons, List.prod_cons] at ih ⊢
    linear_combination (1 - a.2) * ih

lemma gridInstance_params {b δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 < b - n * δ) :
    ∀ a ∈ gridInstance b δ n, 0 < a.1 ∧ 0 < a.2 ∧ a.2 < 1 := by
  have hb : 1 < b := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have key : ∀ (m : ℕ) (u : ℝ), 1 < u - m * δ →
      ∀ a ∈ gridTri (Rgap u) (downGrid u δ m), 0 < a.1 ∧ 0 < a.2 ∧ a.2 < 1 := by
    intro m
    induction m with
    | zero => intro u _ a ha; simp [downGrid, gridTri] at ha
    | succ m ih =>
      intro u hu a ha
      have hv1 : 1 < u - δ := by push_cast at hu; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      simp only [downGrid, gridTri, List.mem_cons] at ha
      rcases ha with rfl | ha
      · have hΔ : 0 < Rgap (u - δ) - Rgap u :=
          sub_pos.2 (strictAntiOn_Rgap hv1 (by linarith : (1 : ℝ) < u) (sub_lt_self u hδ))
        refine ⟨by linarith, div_pos hΔ (by linarith), ?_⟩
        rw [div_lt_one (by linarith)]; linarith
      · exact ih (u - δ) (by push_cast at hu ⊢; linarith) a ha
  intro a ha
  simp only [gridInstance, gridTri, List.mem_cons] at ha
  rcases ha with rfl | ha
  · have hR := Rgap_pos hb
    simp only [sub_zero]
    refine ⟨by linarith, div_pos hR (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]; linarith
  · exact key n b hn a ha

/-- **Lemma 6 of Jin, Lu, Tang and Xiao, finite form.** For every ε > 0 there is a list l of
pairs (vᵢ, qᵢ) with vᵢ > 0 and 0 < qᵢ < 1 such that 1 − x⁻² ≤ triProd l x for every x > 1 (their
constraint (C3.1)) and ∫₁^∞ (1 − e^{−Q}) − ε ≤ excess l. -/
theorem exists_grid {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List (ℝ × ℝ), (∀ a ∈ l, 0 < a.1 ∧ 0 < a.2 ∧ a.2 < 1) ∧
      (∀ x, 1 < x → 1 - (x ^ 2)⁻¹ ≤ triProd l x) ∧ (∫ t in Ioi 1, integrand t) - ε ≤ excess l := by
  -- reduce to `ε ≤ 1`
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set a := 1 + e / 16 with ha
  set b := 64 / e + 2 with hb
  have ha1 : 1 < a := by rw [ha]; linarith [div_pos he0 (by norm_num : (0 : ℝ) < 16)]
  have ha2 : a < 2 := by rw [ha]; linarith [div_le_div_of_nonneg_right he1 (by norm_num :
    (0 : ℝ) ≤ 16)]
  have hb2 : 2 ≤ b := by rw [hb]; linarith [div_pos (by norm_num : (0 : ℝ) < 64) he0]
  have hab : a < b := by linarith
  have hbe : 64 / e ≤ b := by rw [hb]; linarith
  set M := 3 / (a * (a ^ 2 - 1))
  have hM : 0 < M := by have : 0 < a ^ 2 - 1 := by nlinarith
                        positivity
  set C1 := M + Q a / a + 1 / (a - 1) with hC1def
  have hC1 : 0 < C1 := by
    have := Q_pos ha1
    have : 0 < 1 / (a - 1) := by apply div_pos one_pos; linarith
    have : 0 ≤ Q a / a := div_nonneg (Q_pos ha1).le (by linarith)
    linarith
  set dmax := min (a - 1) (e / (16 * C1)) with hdmax
  have hdmax0 : 0 < dmax := lt_min (by linarith) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / dmax)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (by linarith) hdmax0.le) hn
  set δ := (b - a) / n with hδdef
  have hδ : 0 < δ := div_pos (by linarith) hn0
  have hδmax : δ ≤ dmax := by
    rw [hδdef, div_le_iff₀ hn0]
    rw [div_lt_iff₀ hdmax0] at hn
    linarith
  have hδ1 : δ ≤ a - 1 := hδmax.trans (min_le_left _ _)
  have hδ2 : δ * C1 ≤ e / 16 := by
    have := hδmax.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hnδ : b - n * δ = a := by rw [hδdef]; field_simp; ring
  have hC : GridConstants a b δ := ⟨ha1, hab.le, hδ, hδ1⟩
  refine ⟨gridInstance b δ n, gridInstance_params hδ (by rw [hnδ]; exact ha1),
    fun x hx => gridInstance_feasible hδ (by rw [hnδ]; exact ha1) hx, ?_⟩
  have hex := gridInstance_excess_ge hC hnδ
  -- bounds on `θ`
  have hβ : Rgap b / b ≤ e / 16 := by
    have hb1 : 1 < b := by linarith
    have h1 : Rgap b / b = -log (1 - (b ^ 2)⁻¹) := by unfold Rgap; field_simp
    rw [h1]
    refine (neg_log_le_inv hb1).trans ?_
    have hb3 : b ≤ b ^ 2 - 1 := by nlinarith
    calc 1 / (b ^ 2 - 1) ≤ 1 / b := one_div_le_one_div_of_le (by linarith) hb3
      _ ≤ 1 / (64 / e) := one_div_le_one_div_of_le (by positivity) hbe
      _ ≤ e / 16 := by
          rw [one_div_div]
          exact div_le_div_of_nonneg_left he0.le (by norm_num) (by norm_num)
  set s := Rgap b / b + M * δ + δ / a * Q a with hs
  have hs_le : s + δ / (a - 1) ≤ e / 8 := by
    have e1 : M * δ + δ / a * Q a + δ / (a - 1) = δ * C1 := by
      rw [hC1def]; ring
    have : s + δ / (a - 1) = Rgap b / b + (M * δ + δ / a * Q a + δ / (a - 1)) := by
      rw [hs]; ring
    rw [this, e1]; linarith
  have hs0 : 0 ≤ s := by
    have := (Rgap_pos (by linarith : (1 : ℝ) < b))
    have := (Q_pos ha1)
    rw [hs]; positivity
  have ht1 : 0 ≤ 1 - δ / (a - 1) := by rw [sub_nonneg, div_le_one (by linarith)]; exact hδ1
  have hθlo : 1 - e / 8 ≤ gridTheta a b δ := by
    unfold gridTheta
    change 1 - e / 8 ≤ exp (-s) * (1 - δ / (a - 1))
    have h1 : 1 - s ≤ exp (-s) := by linarith [add_one_le_exp (-s)]
    have h2 : (1 - s) * (1 - δ / (a - 1)) ≤ exp (-s) * (1 - δ / (a - 1)) :=
      mul_le_mul_of_nonneg_right h1 ht1
    have h3 : 0 ≤ s * (δ / (a - 1)) := mul_nonneg hs0 (div_nonneg hδ.le (by linarith))
    nlinarith
  -- bounds on the potential difference
  have hX0 : 0 ≤ potential a - potential b := by
    have h := step_le_potential ha1 hab.le
    have hD : 0 ≤ (Rgap a - Rgap b) - (Q a - Q b) := by
      have h1 := (AnonymousPricingConstant.Q_sub_le_R_sub_le ha1 hab.le).1
      rw [← Rgap_eq_R] at h1
      have hQ : 0 ≤ Q a - Q b := sub_nonneg.2
        (AnonymousPricingConstant.strictAntiOn_Q.antitoneOn ha1 (by linarith : (1 : ℝ) < b) hab.le)
      have := le_mul_of_one_le_left hQ ha1.le
      linarith
    nlinarith [exp_pos (-Q a)]
  have hX3 : potential a - potential b ≤ 3 := by
    have h1 : potential a ≤ (∫ t in Ioi 1, integrand t) := potential_le ha1
    have := potential_nonneg (by linarith : (1 : ℝ) < b)
    have := AnonymousPricingConstant.cStar_lt_three
    rw [cStar] at this
    linarith
  have hXlo : (∫ t in Ioi 1, integrand t) - e / 16 - e / 16 ≤ potential a - potential b := by
    have h1 := gapIntegral_le_potential_add ha1
    have h2 := potential_le_four_div hb2
    have h3 : 4 / b ≤ e / 16 := by
      calc 4 / b ≤ 4 / (64 / e) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hbe
        _ = e / 16 := by field_simp; ring
    have h4 : a - 1 = e / 16 := by rw [ha]; ring
    linarith
  have hθ1 : gridTheta a b δ ≤ 1 := by
    unfold gridTheta
    change exp (-s) * (1 - δ / (a - 1)) ≤ 1
    have h1 : exp (-s) ≤ 1 := by rw [exp_le_one_iff]; linarith
    have h2 : 1 - δ / (a - 1) ≤ 1 := by
      linarith [div_nonneg hδ.le (by linarith : (0 : ℝ) ≤ a - 1)]
    calc exp (-s) * (1 - δ / (a - 1)) ≤ 1 * 1 := mul_le_mul h1 h2 ht1 zero_le_one
      _ = 1 := one_mul 1
  have k1 : (1 - e / 8) * (potential a - potential b) ≤
      gridTheta a b δ * (potential a - potential b) := mul_le_mul_of_nonneg_right hθlo hX0
  have k2 : e / 8 * (potential a - potential b) ≤ e / 8 * 3 :=
    mul_le_mul_of_nonneg_left hX3 (by positivity)
  linarith

/-! ### The finite regular family -/

variable (l : List (ℝ × ℝ)) (N : ℝ)

/-- Buyers: `none` has the limiting triangular law `TRI(∞)`, `some none` the value `1`, and
`some (some i)` the triangular law `TRI(vᵢ, qᵢ)`. -/
noncomputable def familyLaw : Option (Option (Fin l.length)) → Measure ℝ
  | none => equalRevenueLaw
  | some none => Measure.dirac 1
  | some (some i) => triLaw l[i].1 l[i].2

/-- Prices: `N` to the `TRI(∞)` buyer, `vᵢ` to triangular buyer `i`, `1` to the last. -/
noncomputable def familyPrice : Option (Option (Fin l.length)) → ℝ
  | none => N
  | some none => 1
  | some (some i) => l[i].1

/-- The order: the `TRI(∞)` buyer first, then the triangular buyers, then the value `1`. -/
def familyOrder : List (Option (Option (Fin l.length))) :=
  none :: ((List.finRange l.length).map fun i => some (some i)) ++ [some none]

variable {l N}

lemma familyOrder_nodup : (familyOrder l).Nodup := by
  unfold familyOrder
  rw [List.cons_append, List.nodup_cons, List.nodup_append]
  refine ⟨by simp, (List.nodup_finRange _).map (fun a b h => by simpa using h),
    List.nodup_singleton _, ?_⟩
  simp

lemma mem_familyOrder : ∀ i, i ∈ familyOrder l
  | none => by simp [familyOrder]
  | some none => by simp [familyOrder]
  | some (some i) => by simp [familyOrder]

lemma familyLaw_regular (hl : ∀ a ∈ l, 0 < a.1 ∧ 0 < a.2 ∧ a.2 < 1) :
    ∀ i, IsRegularLaw (familyLaw l i)
  | none => isRegularLaw_equalRevenueLaw
  | some none => isRegularLaw_dirac_one
  | some (some i) => by
    obtain ⟨h1, h2, h3⟩ := hl l[i] (List.getElem_mem _)
    exact isRegularLaw_triLaw h1 h2 h3

lemma familyPrice_nonneg (hl : ∀ a ∈ l, 0 < a.1 ∧ 0 < a.2 ∧ a.2 < 1) (hN : 0 ≤ N) :
    ∀ i, 0 ≤ familyPrice l N i
  | none => hN
  | some none => zero_le_one
  | some (some i) => (hl l[i] (List.getElem_mem _)).1.le

lemma familyAP_eq (hl : ∀ a ∈ l, 0 < a.1 ∧ 0 < a.2 ∧ a.2 < 1) (x : ℝ) :
    anonymousRevenue (familyLaw l) x = x * (1 - refuseProb equalRevenueLaw x *
      (refuseProb (Measure.dirac 1) x * triProd l x)) := by
  unfold anonymousRevenue
  rw [Fintype.prod_option, Fintype.prod_option]
  congr 3
  simp only [familyLaw]
  have : ∀ i : Fin l.length, refuseProb (triLaw l[i].1 l[i].2) x = triRefuse l[i].1 l[i].2 x :=
    fun i => by
      obtain ⟨h1, h2, h3⟩ := hl l[i] (List.getElem_mem _)
      exact refuseProb_triLaw h1 h2 h3 x
  simp only [this]
  congr 1
  exact Fin.prod_univ_fun_getElem l fun a => triRefuse a.1 a.2 x

lemma familyAP_le_one (hl : ∀ a ∈ l, 0 < a.1 ∧ 0 < a.2 ∧ a.2 < 1)
    (hc : ∀ x, 1 < x → 1 - (x ^ 2)⁻¹ ≤ triProd l x) {x : ℝ} (hx : 0 ≤ x) :
    anonymousRevenue (familyLaw l) x ≤ 1 := by
  rw [familyAP_eq hl]
  have hvalid : Valid l := fun a ha => ⟨(hl a ha).1.le, (hl a ha).2.1.le, (hl a ha).2.2.le⟩
  have hP0 := triProd_nonneg hvalid x
  have hr0 := refuseProb_nonneg equalRevenueLaw x
  have hd0 := refuseProb_nonneg (Measure.dirac (1 : ℝ)) x
  rcases le_or_gt x 1 with hx1 | hx1
  · have : 0 ≤ refuseProb equalRevenueLaw x * (refuseProb (Measure.dirac 1) x * triProd l x) :=
      by positivity
    nlinarith
  · rw [refuseProb_equalRevenueLaw (by linarith), refuseProb_dirac_one hx1, one_mul]
    have h := hc x hx1
    have hx0 : 0 < x := by linarith
    have e : x * (1 - x / (x + 1) * (1 - (x ^ 2)⁻¹)) = 1 := by field_simp; ring
    calc x * (1 - x / (x + 1) * triProd l x) ≤ x * (1 - x / (x + 1) * (1 - (x ^ 2)⁻¹)) := by
          apply mul_le_mul_of_nonneg_left _ hx0.le
          have : 0 ≤ x / (x + 1) := by positivity
          nlinarith
      _ = 1 := e

lemma familyAP_one (hl : ∀ a ∈ l, 0 < a.1 ∧ 0 < a.2 ∧ a.2 < 1) :
    anonymousRevenue (familyLaw l) 1 = 1 := by
  rw [familyAP_eq hl]
  have : refuseProb (Measure.dirac (1 : ℝ)) 1 = 0 := by
    rw [refuseProb, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
    simp [Set.indicator]
  rw [this]; ring

lemma familySeqRevenue_eq (hl : ∀ a ∈ l, 0 < a.1 ∧ 0 < a.2 ∧ a.2 < 1) (hN : 0 < N) :
    seqRevenue (familyLaw l) (familyOrder l) (familyPrice l N) =
      N / (N + 1) * (2 + excess l) := by
  unfold seqRevenue familyOrder
  have hmid : ((List.finRange l.length).map fun i => some (some i)).map
      (fun i => (familyPrice l N i, acceptProb (familyLaw l i) (familyPrice l N i))) = l := by
    rw [List.map_map]
    have : ∀ i : Fin l.length, (fun i => (familyPrice l N i, acceptProb (familyLaw l i)
        (familyPrice l N i))) (some (some i)) = (fun a : ℝ × ℝ => a) l[i] := by
      intro i
      obtain ⟨h1, h2, h3⟩ := hl l[i] (List.getElem_mem _)
      simp only [familyPrice, familyLaw, acceptProb_triLaw_self h1 h2 h3]
    rw [show ((fun i => (familyPrice l N i, acceptProb (familyLaw l i) (familyPrice l N i))) ∘
        fun i : Fin l.length => some (some i)) = fun i => (fun a : ℝ × ℝ => a) l[i] from
      funext this]
    rw [← List.ofFn_eq_map]
    exact (List.ofFn_getElem_eq_map l fun a => a).trans (List.map_id' l)
  rw [List.cons_append, List.map_cons, List.map_append, hmid]
  simp only [List.map_cons, List.map_nil, seqRevenueList, familyPrice, familyLaw]
  rw [seqRevenueList_append]
  simp only [seqRevenueList]
  rw [acceptProb_equalRevenueLaw hN, acceptProb_dirac_one, ite_eq_left le_rfl]
  have := excess_add_survProd l
  field_simp
  linear_combination (N + N ^ 2) * this

/-- **Theorem 1, lower bound.** For every `ε > 0` there is a finite family of independent
regular buyers whose best anonymous revenue over nonnegative prices is `1` (attained at the
price `1`) and a sequential posted-price mechanism with nonnegative prices, visiting every buyer
once, whose revenue formula `seqRevenue` is at least `C* - ε`. -/
theorem exists_regular_family {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (μ : ι → Measure ℝ) (order : List ι) (price : ι → ℝ),
      (∀ i, IsRegularLaw (μ i)) ∧ order.Nodup ∧ (∀ i, i ∈ order) ∧ (∀ i, 0 ≤ price i) ∧
      (∀ x, 0 ≤ x → anonymousRevenue μ x ≤ 1) ∧ anonymousRevenue μ 1 = 1 ∧
      cStar - ε ≤ seqRevenue μ order price := by
  suffices H : ∀ e, 0 < e → e ≤ 1 → ∃ (ι : Type) (_ : Fintype ι) (μ : ι → Measure ℝ)
      (order : List ι) (price : ι → ℝ), (∀ i, IsRegularLaw (μ i)) ∧ order.Nodup ∧
      (∀ i, i ∈ order) ∧ (∀ i, 0 ≤ price i) ∧ (∀ x, 0 ≤ x → anonymousRevenue μ x ≤ 1) ∧
      anonymousRevenue μ 1 = 1 ∧ cStar - e ≤ seqRevenue μ order price by
    obtain ⟨ι, hι, μ, order, price, h1, h2, h2', h3, h4, h5, h6⟩ :=
      H (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
    exact ⟨ι, hι, μ, order, price, h1, h2, h2', h3, h4, h5, by linarith [min_le_left ε 1]⟩
  intro ε hε hε1
  obtain ⟨l, hl, hc, hex⟩ := exists_grid (ε := ε / 2) (by linarith)
  have hK0 := integral_Ioi_nonneg_of_gt le_rfl
  have hK3 : ∫ t in Ioi 1, integrand t ≤ 3 := by
    have h := AnonymousPricingConstant.cStar_lt_three
    rw [cStar] at h
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (10 / ε)
  have hN0 : (0 : ℝ) < N := lt_trans (div_pos (by norm_num) hε) hN
  refine ⟨_, inferInstance, familyLaw l, familyOrder l, familyPrice l N, familyLaw_regular hl,
    familyOrder_nodup, mem_familyOrder, familyPrice_nonneg hl hN0.le,
    fun x hx => familyAP_le_one hl hc hx,
    familyAP_one hl, ?_⟩
  rw [familySeqRevenue_eq hl hN0, cStar]
  have h1 : (N : ℝ) / (N + 1) = 1 - 1 / (N + 1) := by field_simp; ring
  have h2 : 1 / (N + 1) ≤ ε / 10 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    rw [div_lt_iff₀ hε] at hN
    linarith
  have h3 : (0 : ℝ) ≤ 1 / (N + 1) := by positivity
  rw [h1]
  have hbig : 2 + (∫ t in Ioi 1, integrand t) - ε / 2 ≤ 2 + excess l := by linarith
  have h4 : (1 : ℝ) / (N + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hw : (0 : ℝ) ≤ 1 - 1 / (N + 1) := by linarith
  by_cases hpos : 2 + excess l ≤ 5
  · have : 1 / ((N : ℝ) + 1) * (2 + excess l) ≤ ε / 10 * 5 :=
      mul_le_mul h2 hpos (by linarith) (by positivity)
    nlinarith
  · push Not at hpos
    have k1 : (1 - 1 / ((N : ℝ) + 1)) * 5 ≤ (1 - 1 / ((N : ℝ) + 1)) * (2 + excess l) :=
      mul_le_mul_of_nonneg_left hpos.le hw
    have k2 : 2 + (∫ t in Ioi 1, integrand t) - ε ≤ (1 - 1 / ((N : ℝ) + 1)) * 5 := by nlinarith
    linarith

/-! ### The supremum -/

/-- The ratios `SPM / AP` over finite families of independent regular buyers, sequential
posted-price mechanisms (duplicate-free order, nonnegative prices), with `SPM` the revenue
formula `seqRevenue` and `AP` the least upper bound of `anonymousRevenue` over nonnegative
prices. -/
def sequentialAnonymousRatios : Set ℝ :=
  {r | ∃ (ι : Type) (_ : Fintype ι) (μ : ι → Measure ℝ) (order : List ι) (price : ι → ℝ)
      (A : ℝ), (∀ i, IsRegularLaw (μ i)) ∧ order.Nodup ∧ (∀ i, 0 ≤ price i) ∧ 0 < A ∧
      IsLUB (anonymousRevenue μ '' Ici 0) A ∧ r = seqRevenue μ order price / A}

/-- **Theorem 1 (Jin, Lu, Tang and Xiao).** In the asymmetric regular setting, the supremum of
`SPM / AP` is `C* = 2 + ∫₁^∞ (1 - e^{-Q(x)}) dx`. -/
theorem isLUB_sequentialAnonymousRatios : IsLUB sequentialAnonymousRatios cStar := by
  constructor
  · rintro r ⟨ι, _, μ, order, price, A, hμ, hnd, hp, hA, hlub, rfl⟩
    rw [div_le_iff₀ hA]
    exact seqRevenue_le_cStar_mul hμ hnd hp fun x hx => hlub.1 ⟨x, hx, rfl⟩
  · intro c hc
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨ι, _, μ, order, price, hμ, hnd, -, hp, hle, h1, hS⟩ := exists_regular_family hε
    have hlub : IsLUB (anonymousRevenue μ '' Ici 0) 1 :=
      IsGreatest.isLUB ⟨⟨1, mem_Ici.2 zero_le_one, h1⟩, by
        rintro y ⟨x, hx, rfl⟩; exact hle x hx⟩
    have := hc ⟨ι, inferInstance, μ, order, price, 1, hμ, hnd, hp, one_pos, hlub, by rw [div_one]⟩
    linarith

end MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
