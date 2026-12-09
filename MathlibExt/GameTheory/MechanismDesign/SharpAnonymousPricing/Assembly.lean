/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Maximizer
public import MathlibExt.GameTheory.MechanismDesign.JQCompact.MaximizerSellers

@[expose] public section

/-! # Case I.1 at the capped lex-maximizer

`JQCompact.exists_lexMax_chop_capped_of_base` gives a lex-maximizer `x` of
`(r₀ + Σ cᵢ, r₀ + Σ dᵢ)` over the capped feasible family `chopCapped`. At such a point:

* `chopFeasible_iff`: law-level feasibility is curve-level feasibility of `famCurves x` (the
  equal-revenue buyer with mass `r₀ + Σ dᵢ` in front of the curves `raiseChop rᵢ aᵢ cᵢ dᵢ`);
* `maximizer_no_raise`: no buyer below its cap admits a feasible strict intercept raise (`hull`);
  a wrapper of the public `JQCompact.exists_one_lt_integral_anonymousReceipt_of_raise`;
* `maximizer_lemma6`: every buyer with `dₖ < cₖ` satisfies the chord form of Lemma 6 with
  respect to the equal-revenue mass `r₀ + Σ dᵢ` (otherwise the re-chop `dₖ := cₖ` improves); a
  wrapper of the public `JQCompact.exists_lt_chord_of_lt`;
* `maximizer_seller`: for any `β > 1` above which the instance earns strictly less than `1`, and
  with endpoint masses summing to less than `1`, every buyer that sells at `β` is below its cap,
  is affine on `[0, Q]` (`Q` its selling probability at `β`) with slope `m > 1`, and has the
  `lemma11` tail form `leftCDF = 1 - g(0)/(p - m)` for every `p > β`; a wrapper of the public
  `JQCompact.sellers_of_isLexMax`.

Not assembled here (named obligations): the existence of such a `β` with `AP(β) = 1` when the
endpoint masses sum to less than `1`; the right derivative of `AP` at `β` (zero, or a kinked
seller with `b > 0` for `bullet2`, or a contradiction below `β`); a seller with `g(0) = 0` (an
atom at `β`). -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

open MathlibExt.GameTheory.MechanismDesign.JQCompact (chopLaws ChopFeasible chopCapped
  chopAdmissible)

variable {n : ℕ} {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ} {r₀ : ℝ}

/-- `famCurves r a r₀ x` is `Fin.cons (fun q => (r₀ + ∑ i, (x i).2) * (1 - q)) (fun i =>
raiseChop (r i) (a i) (x i).1 (x i).2)`. -/
noncomputable def famCurves (r : Fin n → ℝ → ℝ) (a : Fin n → ℝ) (r₀ : ℝ) (x : Fin n → ℝ × ℝ) :
    Fin (n + 1) → ℝ → ℝ :=
  Fin.cons (fun q => (r₀ + ∑ i, (x i).2) * (1 - q)) fun i => raiseChop (r i) (a i) (x i).1 (x i).2

/-- `InBox r a x` asserts that for every `i`, `r i 0 ≤ (x i).1`, `0 ≤ (x i).2 ≤ (x i).1`, and
`(x i).1 ≤ r i (a i)`. -/
def InBox (r : Fin n → ℝ → ℝ) (a : Fin n → ℝ) (x : Fin n → ℝ × ℝ) : Prop :=
  ∀ i, r i 0 ≤ (x i).1 ∧ 0 ≤ (x i).2 ∧ (x i).2 ≤ (x i).1 ∧ (x i).1 ≤ r i (a i)

lemma inBox_of_mem {x : Fin n → ℝ × ℝ} (hx : x ∈ chopCapped r a r₀) : InBox r a x := fun i =>
  ⟨(hx.1.1 i).1, (hx.1.1 i).2.1, (hx.1.1 i).2.2, hx.2 i⟩

lemma shape_of_inBox (h2 : ∀ i, Lemma2Shape (r i) (a i)) {x : Fin n → ℝ × ℝ} (hx : InBox r a x)
    (i : Fin n) : Lemma2Shape (raiseChop (r i) (a i) (x i).1 (x i).2) (a i) :=
  lemma2Shape_raiseChop (h2 i) (hx i).1 (hx i).2.2.2 (hx i).2.1 (hx i).2.2.1

/-- For `n` curves with `Lemma2Shape (r i) (a i)`, `r₀ ≥ 0`, and `InBox r a x`, `ChopFeasible r
a r₀ x ↔ ∀ p > 1, apCurve (famCurves r a r₀ x) p ≤ 1`. -/
theorem chopFeasible_iff (h2 : ∀ i, Lemma2Shape (r i) (a i)) (hr₀ : 0 ≤ r₀)
    {x : Fin n → ℝ × ℝ} (hx : InBox r a x) :
    ChopFeasible r a r₀ x ↔ ∀ p > 1, apCurve (famCurves r a r₀ x) p ≤ 1 := by
  have hb : 0 ≤ r₀ + ∑ i, (x i).2 := add_nonneg hr₀ (Finset.sum_nonneg fun i _ => (hx i).2.1)
  have hlaw : (fun j => (chopLaws r a r₀ x j : Measure ℝ)) =
      Fin.cons (equalRevenueLaw (r₀ + ∑ i, (x i).2))
        (fun i => valueLaw (raiseChop (r i) (a i) (x i).1 (x i).2)) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]; rfl
    · simp only [Fin.cons_succ]; rfl
  have key : ∀ p, apRevenueAt (fun j => (chopLaws r a r₀ x j : Measure ℝ)) p =
      apCurve (famCurves r a r₀ x) p := fun p => by
    rw [hlaw]
    exact apRevenueAt_cons_equalRevenue hb (fun i => (shape_of_inBox h2 hx i).concave)
      (fun i => (shape_of_inBox h2 hx i).cont) (fun i => (shape_of_inBox h2 hx i).zero_nonneg) p
  have key0 : ∀ p, (∫ v, SingleItemPricing.anonymousReceipt p v
      ∂Measure.pi (fun j => (chopLaws r a r₀ x j : Measure ℝ))) =
      apRevenueAt (fun j => (chopLaws r a r₀ x j : Measure ℝ)) p := fun p => by
    rw [SingleItemPricing.expectedAnonymousRevenue_eq]; rfl
  unfold ChopFeasible
  simp only [key0, key]

/-- For `n` curves with `Lemma2Shape (r i) (a i)`, `r₀ ≥ 0`, `InBox r a x`, and any `p`, `∫ v,
anonymousReceipt p v ∂Measure.pi (chopLaws r a r₀ x) = apCurve (famCurves r a r₀ x) p`. -/
theorem integral_chopLaws_eq (h2 : ∀ i, Lemma2Shape (r i) (a i)) (hr₀ : 0 ≤ r₀)
    {x : Fin n → ℝ × ℝ} (hx : InBox r a x) (p : ℝ) :
    (∫ v, SingleItemPricing.anonymousReceipt p v
      ∂Measure.pi (fun j => (chopLaws r a r₀ x j : Measure ℝ))) =
      apCurve (famCurves r a r₀ x) p := by
  have hb : 0 ≤ r₀ + ∑ i, (x i).2 := add_nonneg hr₀ (Finset.sum_nonneg fun i _ => (hx i).2.1)
  have hlaw : (fun j => (chopLaws r a r₀ x j : Measure ℝ)) =
      Fin.cons (equalRevenueLaw (r₀ + ∑ i, (x i).2))
        (fun i => valueLaw (raiseChop (r i) (a i) (x i).1 (x i).2)) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]; rfl
    · simp only [Fin.cons_succ]; rfl
  rw [SingleItemPricing.expectedAnonymousRevenue_eq]
  change apRevenueAt (fun j => (chopLaws r a r₀ x j : Measure ℝ)) p = _
  rw [hlaw]
  exact apRevenueAt_cons_equalRevenue hb (fun i => (shape_of_inBox h2 hx i).concave)
    (fun i => (shape_of_inBox h2 hx i).cont) (fun i => (shape_of_inBox h2 hx i).zero_nonneg) p

/-- If `rr i q = ss i q` for all `i` and `q ∈ [0, 1]`, then `apCurve rr p = apCurve ss p`. -/
lemma apCurve_congr_on {N : ℕ} {rr ss : Fin N → ℝ → ℝ}
    (h : ∀ i, ∀ q ∈ Icc (0 : ℝ) 1, rr i q = ss i q) (p : ℝ) : apCurve rr p = apCurve ss p :=
  apCurve_congr fun i => sellQuantile_congr_on (h i) p

/-- For `f` continuous on `[0, 1]`, `c ≤ c'`, and `q ∈ [0, 1]`, `hull f c q ≤ hull f c' q`. -/
lemma hull_mono_c {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {c c' : ℝ} (hcc : c ≤ c') {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) : hull f c q ≤ hull f c' q :=
  csInf_le_csInf (bddBelow_hull hq) ((majorants_nonempty hf c').image _)
    (image_mono fun _ hab => ⟨hcc.trans hab.1, hab.2⟩)

lemma sum_update_fst (x : Fin n → ℝ × ℝ) (k : Fin n) (v : ℝ × ℝ) :
    ∑ i, (Function.update x k v i).1 = ∑ i, (x i).1 + (v.1 - (x k).1) := by
  have h := Finset.add_sum_erase Finset.univ (fun i => (Function.update x k v i).1)
    (Finset.mem_univ k)
  have h' := Finset.add_sum_erase Finset.univ (fun i => (x i).1) (Finset.mem_univ k)
  have he : ∑ i ∈ Finset.univ.erase k, (Function.update x k v i).1 =
      ∑ i ∈ Finset.univ.erase k, (x i).1 :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self] at h
  linarith

lemma sum_update_snd (x : Fin n → ℝ × ℝ) (k : Fin n) (v : ℝ × ℝ) :
    ∑ i, (Function.update x k v i).2 = ∑ i, (x i).2 + (v.2 - (x k).2) := by
  have h := Finset.add_sum_erase Finset.univ (fun i => (Function.update x k v i).2)
    (Finset.mem_univ k)
  have h' := Finset.add_sum_erase Finset.univ (fun i => (x i).2) (Finset.mem_univ k)
  have he : ∑ i ∈ Finset.univ.erase k, (Function.update x k v i).2 =
      ∑ i ∈ Finset.univ.erase k, (x i).2 :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self] at h
  linarith

/- The lex-max property, as used below. -/
def IsLexMax (r : Fin n → ℝ → ℝ) (a : Fin n → ℝ) (r₀ : ℝ) (x : Fin n → ℝ × ℝ) : Prop :=
  x ∈ chopCapped r a r₀ ∧ ∀ y ∈ chopCapped r a r₀,
    r₀ + ∑ i, (y i).1 < r₀ + ∑ i, (x i).1 ∨
      (r₀ + ∑ i, (y i).1 = r₀ + ∑ i, (x i).1 ∧ r₀ + ∑ i, (y i).2 ≤ r₀ + ∑ i, (x i).2)

section Maximizer

variable (h2 : ∀ i, Lemma2Shape (r i) (a i)) (hr₀ : 0 ≤ r₀) {x : Fin n → ℝ × ℝ}
  (hmax : IsLexMax r a r₀ x)
include h2 hr₀ hmax

/-- **No feasible intercept raise below cap at the capped lexicographic maximizer.** Given
`Lemma2Shape (r i) (a i)`, `r₀ ≥ 0`, `IsLexMax r a r₀ x`, `(x k).1 < r k (a k)`, and `c >
raiseChop (r k) (a k) (x k).1 (x k).2 0`, it is impossible that `apCurve (Function.update
(famCurves r a r₀ x) k.succ (hull (raiseChop (r k) (a k) (x k).1 (x k).2) c)) p ≤ 1` holds for
every `p > 1`. -/
theorem maximizer_no_raise {k : Fin n} (hcap : (x k).1 < r k (a k)) {c : ℝ}
    (hc : raiseChop (r k) (a k) (x k).1 (x k).2 0 < c)
    (hfeas : ∀ p > 1, apCurve (Function.update (famCurves r a r₀ x) k.succ
      (hull (raiseChop (r k) (a k) (x k).1 (x k).2) c)) p ≤ 1) : False := by
  have hbox := inBox_of_mem hmax.1
  have hg := shape_of_inBox h2 hbox k
  obtain ⟨hg0, hga⟩ := raiseChop_values (h2 k) (hbox k).1 (hbox k).2.2.2 (hbox k).2.2.1
  set g := raiseChop (r k) (a k) (x k).1 (x k).2 with hgdef
  set c' := min c (g (a k))
  have hc'0 : g 0 < c' := lt_min hc (by rw [hg0, hga]; linarith)
  obtain ⟨⟨hHc, hHcont, hH0, -, -⟩, -⟩ := interceptHull_shape_of_le hg.concave hg.cont
    hg.zero_nonneg hg.pos hg.lt_one hg.mono hg.lin hc'0.le (min_le_right _ _)
  set gs : Fin n → ℝ → ℝ := fun i => raiseChop (r i) (a i) (x i).1 (x i).2 with hgs
  set b := r₀ + ∑ i, (x i).2
  have hb : 0 ≤ b := add_nonneg hr₀ (Finset.sum_nonneg fun i _ => (hbox i).2.1)
  have hfam : famCurves r a r₀ x = Fin.cons (fun q => b * (1 - q)) gs := rfl
  have hup : ∀ i, ConcaveOn ℝ (Icc 0 1) (Function.update gs k (hull g c') i) ∧
      ContinuousOn (Function.update gs k (hull g c') i) (Icc 0 1) ∧
      0 ≤ Function.update gs k (hull g c') i 0 := by
    intro i
    by_cases hik : i = k
    · rw [hik, Function.update_self]; exact ⟨hHc, hHcont, hH0⟩
    · rw [Function.update_of_ne hik]
      have := shape_of_inBox h2 hbox i
      exact ⟨this.concave, this.cont, this.zero_nonneg⟩
  -- scalar monotonicity in the intercept: feasibility at `c'`
  have hfeas' : ∀ p > 1,
      apCurve (Function.update (famCurves r a r₀ x) k.succ (hull g c')) p ≤ 1 := by
    intro p hp
    refine le_trans (apCurve_mono (fun j => ?_) (fun j q hq => ?_) (by linarith)) (hfeas p hp)
    · rw [hfam, ← Fin.cons_update]
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.cons_zero, sub_zero, mul_one]; exact hb
      · simp only [Fin.cons_succ]; exact (hup i).2.2
    · rw [hfam, ← Fin.cons_update, ← Fin.cons_update]
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.cons_zero, le_refl]
      · simp only [Fin.cons_succ]
        by_cases hik : i = k
        · rw [hik, Function.update_self, Function.update_self]
          exact hull_mono_c hg.cont (min_le_left _ _) hq
        · rw [Function.update_of_ne hik, Function.update_of_ne hik]
  obtain ⟨p, hp, hlt⟩ := JQCompact.exists_one_lt_integral_anonymousReceipt_of_raise
    (fun i => (h2 i).concave) (fun i => (h2 i).cont) (fun i => (h2 i).zero_nonneg)
    (fun i => ⟨(h2 i).pos, (h2 i).lt_one⟩) (fun i => (h2 i).mono) (fun i => (h2 i).lin) hr₀ hmax
    hcap (c := c') hc'0 (min_le_right _ _)
  have hcons : ∀ j, ConcaveOn ℝ (Icc 0 1)
      ((Fin.cons (fun q => b * (1 - q)) (Function.update gs k (hull g c')) :
        Fin (n + 1) → ℝ → ℝ) j) ∧
      ContinuousOn ((Fin.cons (fun q => b * (1 - q)) (Function.update gs k (hull g c')) :
        Fin (n + 1) → ℝ → ℝ) j) (Icc 0 1) ∧
      0 ≤ (Fin.cons (fun q => b * (1 - q)) (Function.update gs k (hull g c')) :
        Fin (n + 1) → ℝ → ℝ) j 0 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]
      exact ⟨equalRevenue_concave b, by fun_prop, by simpa using hb⟩
    · simp only [Fin.cons_succ]; exact hup i
  rw [cons_valueLaw, SingleItemPricing.expectedAnonymousRevenue_eq] at hlt
  change 1 < apRevenueAt (fun j => valueLaw ((Fin.cons (fun q => b * (1 - q))
    (Function.update gs k (hull g c')) : Fin (n + 1) → ℝ → ℝ) j)) p at hlt
  rw [apRevenueAt_valueLaw (fun j => (hcons j).1) (fun j => (hcons j).2.1)
    (fun j => (hcons j).2.2) p, Fin.cons_update, ← hfam] at hlt
  linarith [hfeas' p hp]

/- **Lemma 6 at the maximizer.** A wrapper of the public receipt-level
`JQCompact.exists_lt_chord_of_lt`. -/
theorem maximizer_lemma6 {k : Fin n} (hdc : (x k).2 < (x k).1) :
    ∃ u ∈ Ioc (0 : ℝ) 1, 1 + (r₀ + ∑ i, (x i).2) <
      (raiseChop (r k) (a k) (x k).1 (x k).2 u - raiseChop (r k) (a k) (x k).1 (x k).2 0) / u :=
  JQCompact.exists_lt_chord_of_lt (fun i => (h2 i).concave) (fun i => (h2 i).cont)
    (fun i => (h2 i).zero_nonneg) (fun i => ⟨(h2 i).pos, (h2 i).lt_one⟩) (fun i => (h2 i).mono)
    (fun i => (h2 i).lin) hr₀ hmax hdc

end Maximizer

/-- Given `Lemma2Shape g a₀`, `β > 0`, `0 < sellQuantile g β`, and `g q = g 0 + m * q` on `[0,
sellQuantile g β]`, `β * sellQuantile g β = g 0 + m * sellQuantile g β`. -/
lemma affine_sell_eq {g : ℝ → ℝ} {a₀ : ℝ} (hg : Lemma2Shape g a₀) {β m : ℝ} (hβ : 0 < β)
    (hQ0 : 0 < sellQuantile g β)
    (hm : ∀ q ∈ Icc 0 (sellQuantile g β), g q = g 0 + m * q) :
    β * sellQuantile g β = g 0 + m * sellQuantile g β := by
  set Q := sellQuantile g β
  have hQmem := sellQuantile_mem hg.cont hg.zero_nonneg β
  rw [← hm Q ⟨hQ0.le, le_rfl⟩]
  refine le_antisymm hQmem.2 ?_
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le hQmem.1.2 with hQ1 | hQ1
  · have hQ1' : Q = 1 := hQ1
    have h1 : g Q = 0 := by rw [hQ1']; exact r_one hg
    have h2 : β * Q = β := by rw [hQ1', mul_one]
    linarith
  · exact absurd (le_refl Q) (not_le.mpr (by
      by_contra hle
      push Not at hle
      exact absurd (mul_sellQuantile_eq hg.cont hg.zero_nonneg hQ1) (ne_of_lt hlt)))

section Seller

variable (h2 : ∀ i, Lemma2Shape (r i) (a i)) (hr₀ : 0 ≤ r₀) {x : Fin n → ℝ × ℝ}
  (hmax : IsLexMax r a r₀ x)
include h2 hr₀ hmax

omit hr₀ in
lemma famCurves_cont (j : Fin (n + 1)) : ContinuousOn (famCurves r a r₀ x j) (Icc 0 1) := by
  have hbox := inBox_of_mem hmax.1
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [famCurves, Fin.cons_zero]; fun_prop
  · simp only [famCurves, Fin.cons_succ]; exact (shape_of_inBox h2 hbox i).cont

lemma famCurves_zero_nonneg (j : Fin (n + 1)) : 0 ≤ famCurves r a r₀ x j 0 := by
  have hbox := inBox_of_mem hmax.1
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [famCurves, Fin.cons_zero, sub_zero, mul_one]
    exact add_nonneg hr₀ (Finset.sum_nonneg fun i _ => (hbox i).2.1)
  · simp only [famCurves, Fin.cons_succ]; exact (shape_of_inBox h2 hbox i).zero_nonneg

/-- **Active sellers at the capped maximizer are below cap, affine, and rational-tailed.** Given
`Lemma2Shape (r i) (a i)`, `r₀ ≥ 0`, `IsLexMax r a r₀ x`, `β > 1` with `apCurve (famCurves r a
r₀ x) p < 1` for `p > β`, `∑ j, famCurves r a r₀ x j 0 < 1`, and `0 < sellQuantile g_k β` (where
`g_k = raiseChop (r k) (a k) (x k).1 (x k).2`): we have `(x k).1 < r k (a k)` and there exists
`m > 1` with `g_k q = g_k 0 + m * q` on `[0, sellQuantile g_k β]` and `leftCDF (valueLaw g_k) p
= 1 - g_k 0 / (p - m)` for `p > β`. -/
theorem maximizer_seller {β : ℝ} (hβ : 1 < β)
    (hstrict : ∀ p > β, apCurve (famCurves r a r₀ x) p < 1)
    (htail : ∑ j, famCurves r a r₀ x j 0 < 1) (k : Fin n)
    (hQ0 : 0 < sellQuantile (raiseChop (r k) (a k) (x k).1 (x k).2) β) :
    (x k).1 < r k (a k) ∧ ∃ m, 1 < m ∧
      (∀ q ∈ Icc 0 (sellQuantile (raiseChop (r k) (a k) (x k).1 (x k).2) β),
        raiseChop (r k) (a k) (x k).1 (x k).2 q = raiseChop (r k) (a k) (x k).1 (x k).2 0 + m * q) ∧
      ∀ p > β, leftCDF (valueLaw (raiseChop (r k) (a k) (x k).1 (x k).2)) p =
        1 - raiseChop (r k) (a k) (x k).1 (x k).2 0 / (p - m) := by
  have hbox := inBox_of_mem hmax.1
  have hg := shape_of_inBox h2 hbox k
  have htail' : (r₀ + ∑ i, (x i).2) + ∑ i, raiseChop (r i) (a i) (x i).1 (x i).2 0 < 1 := by
    have := htail
    rw [Fin.sum_univ_succ] at this
    simpa [famCurves] using this
  have hsell : (valueLaw (raiseChop (r k) (a k) (x k).1 (x k).2)).real (Iio β) < 1 := by
    have := leftCDF_valueLaw hg.concave hg.cont hg.zero_nonneg β
    unfold leftCDF at this
    rw [this]; linarith
  obtain ⟨h1, m, hm1, hm, ht⟩ := JQCompact.sellers_of_isLexMax (fun i => (h2 i).concave)
    (fun i => (h2 i).cont) (fun i => (h2 i).zero_nonneg) (fun i => ⟨(h2 i).pos, (h2 i).lt_one⟩)
    (fun i => (h2 i).mono) (fun i => (h2 i).lin) hr₀ hmax hβ
    (fun p hp => by rw [integral_chopLaws_eq h2 hr₀ hbox]; exact hstrict p hp) htail' hsell
  exact ⟨h1, m, hm1, hm, ht⟩

end Seller

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
