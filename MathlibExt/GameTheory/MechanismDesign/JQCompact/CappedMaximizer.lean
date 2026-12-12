/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQCompact.ChopCapped
public import MathlibExt.GameTheory.MechanismDesign.ValueLawReceiptLimit
public import MathlibExt.GameTheory.MechanismDesign.ChopReceipt
public import MathlibExt.GameTheory.MechanismDesign.ChopFeasibility

@[expose] public section

/-! # The capped lexicographic maximizer of the Case I.1 reduction

The family of `JQCompact.Chop`: base curves `rᵢ` continuous and concave on `[0, 1]` with
`rᵢ(0) ≥ 0`, nondecreasing on `[0, aᵢ]` and linear from `(aᵢ, rᵢ(aᵢ))` to `(1, 0)`, `0 < aᵢ < 1`
(the shape of Lemma 2), a special buyer with endpoint revenue `r₀ ≥ 0`, and parameters
`xᵢ = (cᵢ, dᵢ)`. The instance at `x` is `chopLaws x`: the value law of `(r₀ + ∑ dᵢ)(1 - q)` and the
value laws of `hullChop rᵢ aᵢ cᵢ dᵢ`. `F(p)` denotes the expected receipt of the common posted
price `p`, `∫ anonymousReceipt p ∂(Measure.pi (chopLaws x))`; (C0) is `F(p) ≤ 1` at every finite
price `p > 1`. Prices `β` below are finite; nothing is assumed or concluded about `β = ∞`. The
strict endpoint-revenue condition `(r₀ + ∑ dᵢ) + ∑ᵢ gᵢ(0) < 1` (`gᵢ = hullChop rᵢ aᵢ cᵢ dᵢ`) is a
separate hypothesis wherever it is used, not part of (C0).

* `IsLexMax r a r₀ x`: `x` lies in the capped set `chopCapped` (`rᵢ(0) ≤ cᵢ ≤ rᵢ(aᵢ)`,
  `0 ≤ dᵢ ≤ cᵢ`, and (C0)) and maximizes the two objectives `r₀ + ∑ cᵢ`, then `r₀ + ∑ dᵢ`, in
  lexicographic order over that set. This is a maximization over parameters; no revenue is
  claimed to be attained.
* `exists_isLexMax_of_base`: if the base instance (`cᵢ = rᵢ(0)`, `dᵢ = 0`) satisfies (C0), a
  maximizer exists. The set is compact (`isCompact_chopCapped`: the laws are weakly continuous in
  the parameters, (C0) is closed, and (C0) bounds the box) and the objectives are continuous.
* `exists_one_lt_integral_anonymousReceipt_of_raise` (no feasible raise): at a maximizer, for a
  buyer `k` below its cap (`cₖ < rₖ(aₖ)`) and any intercept `c` with `g(0) < c ≤ g(aₖ)`, where
  `g = hullChop rₖ aₖ cₖ dₖ`, replacing buyer `k`'s law by the value law of the raise
  `interceptHull g c` gives a finite price `p > 1` with expected receipt above `1`. Otherwise the
  parameter `(dₖ + c, dₖ)` would be capped and feasible with a larger first objective.
  `exists_one_lt_integral_anonymousReceipt_of_raise_of_continuousOn` extends this to every
  `c > g(0)` whose raise is continuous on `[0, 1]`.
* `exists_lt_chord_of_lt` (Lemma 6 at the maximizer): every buyer `k` with `dₖ < cₖ` has a chord
  from `0` of slope above `1 + (r₀ + ∑ dᵢ)`, `(g(u) - g(0))/u > 1 + (r₀ + ∑ dᵢ)` for some
  `u ∈ (0, 1]`. Otherwise Lemma 6 for the instance (`integral_anonymousReceipt_cons_chop_le_one`)
  makes the re-chopped parameter `(cₖ, cₖ)` feasible, with the same first and a larger second
  objective.
* Facts used by the later files: `concaveOn_mul_one_sub`, `valueLaw_real_Iio_mul_one_sub` (the
  special buyer), `le_apply_knot`, `interceptHull_apply_knot`, `hullChop_apply_knot` (values at the
  knot).

The later steps are `MaximizerSellers`, `MaximizerAtom`, `MaximizerDerivative` and
`MaximizerCritical`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3 (proof of Lemma 7, Case I.1: the instance with
maximum `Δ_r`, raised by the first bullet).
-/

open MeasureTheory Set Filter Topology Asymptotics
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.JQCompact

variable {n : ℕ} {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ} {r₀ : ℝ}


/-- `x` maximizes `(r₀ + ∑ cᵢ, r₀ + ∑ dᵢ)` lexicographically over the capped feasible parameters. -/
def IsLexMax (r : Fin n → ℝ → ℝ) (a : Fin n → ℝ) (r₀ : ℝ) (x : Fin n → ℝ × ℝ) : Prop :=
  x ∈ chopCapped r a r₀ ∧ ∀ y ∈ chopCapped r a r₀,
    r₀ + ∑ i, (y i).1 < r₀ + ∑ i, (x i).1 ∨
      (r₀ + ∑ i, (y i).1 = r₀ + ∑ i, (x i).1 ∧ r₀ + ∑ i, (y i).2 ≤ r₀ + ∑ i, (x i).2)

/- This is `exists_lexMax_chop_capped_of_base` with its conclusion written using `IsLexMax`. -/
theorem exists_isLexMax_of_base (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (hr₀ : 0 ≤ r₀) (h1 : ∀ i, 0 ≤ r i 1) (h0 : ∀ i, 0 ≤ r i 0)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hfeas : ChopFeasible r a r₀ fun i => (r i 0, 0)) : ∃ x, IsLexMax r a r₀ x :=
  let ⟨x, hx, hlex⟩ := exists_lexMax_chop_capped_of_base r₀ hc ha hr₀ h1 h0 hmono hfeas
  ⟨x, hx, hlex⟩

/-- The curve `b (1 - q)` of a special buyer is concave on `[0, 1]`. -/
theorem concaveOn_mul_one_sub (b : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => b * (1 - q)) :=
  ⟨convex_Icc 0 1, fun x _ y _ u v _ _ huv => le_of_eq (by
    simp only [smul_eq_mul]; have : v = 1 - u := by linarith
    subst this; ring)⟩

private lemma sum_update_fst (x : Fin n → ℝ × ℝ) (k : Fin n) (v : ℝ × ℝ) :
    ∑ i, (Function.update x k v i).1 = ∑ i, (x i).1 + (v.1 - (x k).1) := by
  have h := Finset.add_sum_erase Finset.univ (fun i => (Function.update x k v i).1)
    (Finset.mem_univ k)
  have h' := Finset.add_sum_erase Finset.univ (fun i => (x i).1) (Finset.mem_univ k)
  have he : ∑ i ∈ Finset.univ.erase k, (Function.update x k v i).1 =
      ∑ i ∈ Finset.univ.erase k, (x i).1 :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self] at h
  linarith

private lemma sum_update_snd (x : Fin n → ℝ × ℝ) (k : Fin n) (v : ℝ × ℝ) :
    ∑ i, (Function.update x k v i).2 = ∑ i, (x i).2 + (v.2 - (x k).2) := by
  have h := Finset.add_sum_erase Finset.univ (fun i => (Function.update x k v i).2)
    (Finset.mem_univ k)
  have h' := Finset.add_sum_erase Finset.univ (fun i => (x i).2) (Finset.mem_univ k)
  have he : ∑ i ∈ Finset.univ.erase k, (Function.update x k v i).2 =
      ∑ i ∈ Finset.univ.erase k, (x i).2 :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self] at h
  linarith

/-- At every `q ∈ [0, 1]`, a curve of Lemma 2 shape satisfies `f q ≤ f b`. -/
theorem le_apply_knot {f : ℝ → ℝ} {b : ℝ} (h0 : 0 ≤ f 0) (hb0 : 0 < b) (hb1 : b < 1)
    (hmono : MonotoneOn f (Icc 0 b)) (hlin : ∀ q ∈ Icc b 1, f q = f b * (1 - q) / (1 - b))
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : f q ≤ f b := by
  have h1b : 0 < 1 - b := by linarith
  have hfb : 0 ≤ f b := h0.trans (hmono ⟨le_rfl, hb0.le⟩ ⟨hb0.le, le_rfl⟩ hb0.le)
  rcases le_total q b with hqb | hqb
  · exact hmono ⟨hq.1, hqb⟩ ⟨hb0.le, le_rfl⟩ hqb
  · rw [hlin q ⟨hqb, hq.2⟩, mul_div_assoc]
    exact mul_le_of_le_one_right hfb (by rw [div_le_one h1b]; linarith [hq.2])

/-- If `f` is continuous on `[0, 1]`, `b ∈ [0, 1]`, `f q ≤ f b` throughout `[0, 1]`, and `c ≤ f
b`, then `interceptHull f c b = f b`. -/
theorem interceptHull_apply_knot {f : ℝ → ℝ} {b c : ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hle : ∀ q ∈ Icc (0 : ℝ) 1, f q ≤ f b) (hb : b ∈ Icc (0 : ℝ) 1) (hcb : c ≤ f b) :
    interceptHull f c b = f b := by
  refine le_antisymm ?_ (le_interceptHull hc hb)
  have := interceptHull_le_line (r := f) (c := c) hb (ab := (0, f b))
    ⟨hcb, fun x hx => by simpa using hle x hx⟩
  simpa using this

/-- For `b < 1` and any `c, d : ℝ`, `hullChop f b c d b = interceptHull f c b - d`. -/
theorem hullChop_apply_knot (f : ℝ → ℝ) {b : ℝ} (hb1 : b < 1) (c d : ℝ) :
    hullChop f b c d b = interceptHull f c b - d := by
  rw [hullChop_apply, min_self]
  have h1b : (1 - b) ≠ 0 := by linarith
  rw [mul_div_assoc, div_self h1b, mul_one, min_self]

/-- **No feasible capped intercept raise at the lexicographic maximizer.** Let base curves `r i`
be concave and continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`, monotone on `[0, a i]`,
and linear `(r i (a i)) * (1 - q) / (1 - a i)` on `[a i, 1]`, with `r₀ ≥ 0` and `IsLexMax r a r₀
x`. Put `g_k = hullChop (r k) (a k) (x k).1 (x k).2`. If `(x k).1 < r k (a k)` and `g_k 0 < c ≤
g_k (a k)`, then there exists a finite price `p > 1` where replacing buyer `k` by `interceptHull
g_k c` gives expected `anonymousReceipt` strictly above `1`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, §4.3, Case I.1. -/
theorem exists_one_lt_integral_anonymousReceipt_of_raise
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hr₀ : 0 ≤ r₀) {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x) {k : Fin n}
    (hcap : (x k).1 < r k (a k)) {c : ℝ} (hc0 : hullChop (r k) (a k) (x k).1 (x k).2 0 < c)
    (hca : c ≤ hullChop (r k) (a k) (x k).1 (x k).2 (a k)) :
    ∃ p > 1, 1 < ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons (valueLaw fun q => (r₀ + ∑ i, (x i).2) * (1 - q))
        (fun i => valueLaw (Function.update (fun i => hullChop (r i) (a i) (x i).1 (x i).2) k
          (interceptHull (hullChop (r k) (a k) (x k).1 (x k).2) c) i)) :
        Fin (n + 1) → Measure ℝ) := by
  by_contra hno
  push Not at hno
  have hbox : ∀ i, r i 0 ≤ (x i).1 ∧ 0 ≤ (x i).2 ∧ (x i).2 ≤ (x i).1 ∧ (x i).1 ≤ r i (a i) :=
    fun i => ⟨(hmax.1.1.1 i).1, (hmax.1.1.1 i).2.1, (hmax.1.1.1 i).2.2, hmax.1.2 i⟩
  have hsh := fun i => hullChop_shape (hr i) (hc i) (h0 i) (ha i).1 (ha i).2 (hmono i) (hlin i)
    (hbox i).1 (hbox i).2.2.2 (hbox i).2.2.1
  obtain ⟨hgc, hgcont, hg0, hg0nn, hgmono, hglin⟩ := hsh k
  set g := hullChop (r k) (a k) (x k).1 (x k).2 with hgdef
  have hknot : interceptHull (r k) (x k).1 (a k) = r k (a k) :=
    interceptHull_apply_knot (hc k) (fun q hq => le_apply_knot (h0 k) (ha k).1 (ha k).2 (hmono k)
      (hlin k) hq)
      ⟨(ha k).1.le, (ha k).2.le⟩ (hbox k).2.2.2
  have hga : g (a k) = r k (a k) - (x k).2 := by
    rw [hgdef, hullChop_apply_knot _ (ha k).2, hknot]
  obtain ⟨⟨hHc, hHcont, hH0, -, -⟩, -⟩ := interceptHull_shape_of_le hgc hgcont hg0nn (ha k).1
    (ha k).2 hgmono hglin hc0.le hca
  set y := Function.update x k ((x k).2 + c, (x k).2) with hydef
  have hyk : y k = ((x k).2 + c, (x k).2) := Function.update_self k _ x
  have hyi : ∀ i, i ≠ k → y i = x i := fun i hi => Function.update_of_ne hi _ x
  have hybox : ∀ i, r i 0 ≤ (y i).1 ∧ 0 ≤ (y i).2 ∧ (y i).2 ≤ (y i).1 ∧ (y i).1 ≤ r i (a i) := by
    intro i
    by_cases hik : i = k
    · subst hik; rw [hyk]
      rw [hg0] at hc0
      rw [hga] at hca
      exact ⟨by linarith [(hbox i).1], (hbox i).2.1, by linarith [(hbox i).2.2.1], by linarith⟩
    · rw [hyi i hik]; exact hbox i
  have hsum : ∑ i, (y i).2 = ∑ i, (x i).2 := by rw [hydef, sum_update_snd]; simp
  set b := r₀ + ∑ i, (x i).2 with hbdef
  have hb : 0 ≤ b := add_nonneg hr₀ (Finset.sum_nonneg fun i _ => (hbox i).2.1)
  set rr : Fin (n + 1) → ℝ → ℝ :=
    Fin.cons (fun q => b * (1 - q)) (fun i => hullChop (r i) (a i) (y i).1 (y i).2) with hrr
  set ss : Fin (n + 1) → ℝ → ℝ := Fin.cons (fun q => b * (1 - q))
    (Function.update (fun i => hullChop (r i) (a i) (x i).1 (x i).2) k (interceptHull g c))
    with hss
  have hshy := fun i => hullChop_shape (hr i) (hc i) (h0 i) (ha i).1 (ha i).2 (hmono i) (hlin i)
    (hybox i).1 (hybox i).2.2.2 (hybox i).2.2.1
  have hrrp : ∀ j, ConcaveOn ℝ (Icc 0 1) (rr j) ∧ ContinuousOn (rr j) (Icc 0 1) ∧ 0 ≤ rr j 0 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hrr, Fin.cons_zero]
      exact ⟨concaveOn_mul_one_sub b, by fun_prop, by simpa using hb⟩
    · simp only [hrr, Fin.cons_succ]
      exact ⟨(hshy i).1, (hshy i).2.1, (hshy i).2.2.2.1⟩
  have hssp : ∀ j, ConcaveOn ℝ (Icc 0 1) (ss j) ∧ ContinuousOn (ss j) (Icc 0 1) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hss, Fin.cons_zero]
      exact ⟨concaveOn_mul_one_sub b, by fun_prop⟩
    · simp only [hss, Fin.cons_succ]
      by_cases hik : i = k
      · rw [hik, Function.update_self]; exact ⟨hHc, hHcont⟩
      · rw [Function.update_of_ne hik]; exact ⟨(hsh i).1, (hsh i).2.1⟩
  have hd : (x k).2 ≤ interceptHull (r k) (x k).1 (a k) := by
    rw [hknot]; linarith [(hbox k).2.2.1, (hbox k).2.2.2]
  have hle : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1, rr j q ≤ ss j q := by
    intro j q hq
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hrr, hss, Fin.cons_zero, le_refl]
    · simp only [hrr, hss, Fin.cons_succ]
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self, hyk]
        exact hullChop_le_interceptHull (hc i) (h0 i) (ha i).1 (ha i).2 (hmono i) (hlin i)
          (hbox i).2.1 hd hgcont (by linarith) hq
      · rw [Function.update_of_ne hik, hyi i hik]
  have hlawy : (fun j => (chopLaws r a r₀ y j : Measure ℝ)) = fun j => valueLaw (rr j) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hrr, Fin.cons_zero]; rw [chopLaws_zero, hsum]
    · simp only [hrr, Fin.cons_succ]; rfl
  have hlawx : (Fin.cons (valueLaw fun q => b * (1 - q))
      (fun i => valueLaw (Function.update (fun i => hullChop (r i) (a i) (x i).1 (x i).2) k
        (interceptHull g c) i)) : Fin (n + 1) → Measure ℝ) = fun j => valueLaw (ss j) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hss, Fin.cons_zero]
    · simp only [hss, Fin.cons_succ]
  have hfy : ChopFeasible r a r₀ y := by
    intro p hp
    rw [hlawy]
    refine le_trans (integral_anonymousReceipt_mono (fun j => (hrrp j).1) (fun j => (hrrp j).2.1)
      (fun j => (hrrp j).2.2) (fun j => (hssp j).1) (fun j => (hssp j).2) hle (by linarith)) ?_
    rw [← hlawx]
    exact hno p hp
  have hymem : y ∈ chopCapped r a r₀ :=
    ⟨⟨fun i => ⟨(hybox i).1, (hybox i).2.1, (hybox i).2.2.1⟩, hfy⟩, fun i => (hybox i).2.2.2⟩
  have hsum1 : ∑ i, (y i).1 = ∑ i, (x i).1 + ((x k).2 + c - (x k).1) := by
    rw [hydef, sum_update_fst]
  have hgain : 0 < (x k).2 + c - (x k).1 := by rw [hg0] at hc0; linarith
  rcases hmax.2 y hymem with h | ⟨h, -⟩ <;> linarith

/-- Value laws depend on the curve only on `(0, 1]`. -/
private lemma valueLaw_congr_Ioc {s t : ℝ → ℝ} (h : ∀ q ∈ Ioc (0 : ℝ) 1, s q = t q) :
    valueLaw s = valueLaw t := by
  unfold valueLaw quantileLaw
  exact Measure.map_congr ((ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun q hq => by simp only [h q hq]))

/-- The special buyer's value law: for `c ≥ 0` and `p > 0`, `Pr[v < p] = p/(p + c)` under the
value law of `c (1 - q)`. -/
theorem valueLaw_real_Iio_mul_one_sub {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) :
    (valueLaw fun q => c * (1 - q)).real (Iio p) = p / (p + c) := by
  rw [valueLaw_real_Iio (concaveOn_mul_one_sub c) (by fun_prop) (by simpa using hc),
    sellQuantile_equalRevenue hc hp]
  have : p + c ≠ 0 := by linarith
  field_simp
  ring

/-- If `0 ≤ b < 1`, the hull is nondecreasing on `[0, b]`, its intercept is `c`, and `d ≤
interceptHull f c b`, re-chopping agrees with `hullChop f b c c` at every `q ≥ 0`. -/
private lemma chop_hullChop {f : ℝ → ℝ} {b c d : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hmono : MonotoneOn (interceptHull f c) (Icc 0 b)) (hzero : interceptHull f c 0 = c)
    (hd : d ≤ interceptHull f c b) {q : ℝ} (hq : 0 ≤ q) :
    chop (hullChop f b c d) b q = hullChop f b c c q := by
  have h1b : 0 < 1 - b := by linarith
  have hon : ∀ x ∈ Icc (0 : ℝ) b, hullChop f b c d x = interceptHull f c x - d := by
    intro x hx
    rw [hullChop_apply, min_eq_left hx.2]
    refine min_eq_left ?_
    have ht : 1 ≤ (1 - x) / (1 - b) := by rw [le_div_iff₀ h1b]; linarith [hx.2]
    have hxa := hmono hx ⟨hb0, le_rfl⟩ hx.2
    rw [mul_div_assoc]
    nlinarith
  have hg0 : hullChop f b c d 0 = c - d := by rw [hon 0 ⟨le_rfl, hb0⟩, hzero]
  have hfr : ∀ y, 0 ≤ y → hullChop f b c d (min y b) - hullChop f b c d 0 =
      interceptHull f c (min y b) - c := by
    intro y hy
    rw [hon _ ⟨le_min hy hb0, min_le_right _ _⟩, hg0]; ring
  rw [hullChop_apply f b c c q]
  simp only [chop, tailor, chord, flatAfter]
  rw [hfr q hq, hfr b hb0, min_self]

/-- **Lemma 6 at the capped lexicographic maximizer.** Under the Lemma 2 base-curve hypotheses
and `IsLexMax r a r₀ x` with `r₀ ≥ 0`, if `(x k).2 < (x k).1` (positive remaining endpoint
revenue on buyer `k`), then there exists `u ∈ (0, 1]` such that the secant slope `(g_k u - g_k
0) / u` of `g_k = hullChop (r k) (a k) (x k).1 (x k).2` strictly exceeds `1 + (r₀ + ∑ i, (x
i).2)`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, §4.3, Case I.1 and Lemma 6. -/
theorem exists_lt_chord_of_lt
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hr₀ : 0 ≤ r₀) {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x) {k : Fin n}
    (hdc : (x k).2 < (x k).1) :
    ∃ u ∈ Ioc (0 : ℝ) 1, 1 + (r₀ + ∑ i, (x i).2) <
      (hullChop (r k) (a k) (x k).1 (x k).2 u - hullChop (r k) (a k) (x k).1 (x k).2 0) / u := by
  by_contra hno
  push Not at hno
  have hbox : ∀ i, r i 0 ≤ (x i).1 ∧ 0 ≤ (x i).2 ∧ (x i).2 ≤ (x i).1 ∧ (x i).1 ≤ r i (a i) :=
    fun i => ⟨(hmax.1.1.1 i).1, (hmax.1.1.1 i).2.1, (hmax.1.1.1 i).2.2, hmax.1.2 i⟩
  have hsh := fun i => hullChop_shape (hr i) (hc i) (h0 i) (ha i).1 (ha i).2 (hmono i) (hlin i)
    (hbox i).1 (hbox i).2.2.2 (hbox i).2.2.1
  obtain ⟨-, -, hg0, -, hgmono, hglin⟩ := hsh k
  set gs : Fin n → ℝ → ℝ := fun i => hullChop (r i) (a i) (x i).1 (x i).2 with hgs
  set b := r₀ + ∑ i, (x i).2 with hbdef
  have hb : 0 ≤ b := add_nonneg hr₀ (Finset.sum_nonneg fun i _ => (hbox i).2.1)
  have hslope : gs k (a k) - gs k 0 ≤ a k * (1 + b) := by
    have := hno (a k) ⟨(ha k).1, (ha k).2.le⟩
    rw [div_le_iff₀ (ha k).1] at this; linarith
  have hg0' : gs k 0 = (x k).1 - (x k).2 := hg0
  have hlawx : (fun j => (chopLaws r a r₀ x j : Measure ℝ)) =
      (Fin.cons (valueLaw fun q => b * (1 - q)) fun i => valueLaw (gs i) :
        Fin (n + 1) → Measure ℝ) := by
    funext j
    refine Fin.cases rfl (fun i => rfl) j
  have hre := integral_anonymousReceipt_cons_chop_le_one (valueLaw fun q => b * (1 - q))
    (valueLaw fun q => (b + gs k 0) * (1 - q)) hb (fun i => (hsh i).1) (fun i => (hsh i).2.1)
    (fun i => (hsh i).2.2.2.1) (k := k) (ha k).1 (ha k).2 hgmono hglin hslope
    (fun p hp => valueLaw_real_Iio_mul_one_sub hb (by linarith))
    (fun p hp => valueLaw_real_Iio_mul_one_sub (by rw [hg0']; linarith [(hbox k).2.1]) (by
      linarith))
    (fun p hp => by rw [← hlawx]; exact hmax.1.1.2 p hp)
  set y := Function.update x k ((x k).1, (x k).1) with hydef
  have hyk : y k = ((x k).1, (x k).1) := Function.update_self k _ x
  have hyi : ∀ i, i ≠ k → y i = x i := fun i hi => Function.update_of_ne hi _ x
  have hybox : ∀ i, r i 0 ≤ (y i).1 ∧ 0 ≤ (y i).2 ∧ (y i).2 ≤ (y i).1 ∧ (y i).1 ≤ r i (a i) := by
    intro i
    by_cases hik : i = k
    · subst hik; rw [hyk]
      exact ⟨(hbox i).1, by linarith [(hbox i).2.1], le_rfl, (hbox i).2.2.2⟩
    · rw [hyi i hik]; exact hbox i
  have hsum2 : ∑ i, (y i).2 = ∑ i, (x i).2 + ((x k).1 - (x k).2) := by
    rw [hydef, sum_update_snd]
  have hmass : r₀ + ∑ i, (y i).2 = b + gs k 0 := by rw [hsum2, hg0', hbdef]; ring
  have hknot : interceptHull (r k) (x k).1 (a k) = r k (a k) :=
    interceptHull_apply_knot (hc k) (fun q hq => le_apply_knot (h0 k) (ha k).1 (ha k).2 (hmono k)
      (hlin k) hq)
      ⟨(ha k).1.le, (ha k).2.le⟩ (hbox k).2.2.2
  obtain ⟨⟨-, -, -, hHmono, -⟩, hHzero⟩ := interceptHull_shape_of_le (hr k) (hc k) (h0 k)
    (ha k).1 (ha k).2 (hmono k) (hlin k) (hbox k).1 (hbox k).2.2.2
  have hchop : ∀ q, 0 ≤ q → chop (gs k) (a k) q = hullChop (r k) (a k) (x k).1 (x k).1 q :=
    fun q hq => chop_hullChop (ha k).1.le (ha k).2 hHmono hHzero
      (by rw [hknot]; linarith [(hbox k).2.2.1, (hbox k).2.2.2]) hq
  have hlawy : (fun j => (chopLaws r a r₀ y j : Measure ℝ)) =
      (Fin.cons (valueLaw fun q => (b + gs k 0) * (1 - q))
        fun i => valueLaw (Function.update gs k (chop (gs k) (a k)) i) :
        Fin (n + 1) → Measure ℝ) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]; rw [chopLaws_zero, hmass]
    · simp only [Fin.cons_succ]
      rw [chopLaws_succ]
      by_cases hik : i = k
      · rw [hik, Function.update_self, hyk]
        exact valueLaw_congr_Ioc fun q hq => (hchop q hq.1.le).symm
      · rw [Function.update_of_ne hik, hyi i hik]
  have hfy : ChopFeasible r a r₀ y := fun p hp => by rw [hlawy]; exact hre p hp
  have hymem : y ∈ chopCapped r a r₀ :=
    ⟨⟨fun i => ⟨(hybox i).1, (hybox i).2.1, (hybox i).2.2.1⟩, hfy⟩, fun i => (hybox i).2.2.2⟩
  have hsum1 : ∑ i, (y i).1 = ∑ i, (x i).1 := by rw [hydef, sum_update_fst]; simp
  rcases hmax.2 y hymem with h | ⟨-, h⟩ <;> linarith

/-- For continuous `f` on `[0, 1]`, the hull at each unit quantile is nondecreasing in its
intercept parameter. -/
private lemma interceptHull_mono_c {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {c c' : ℝ}
    (hcc : c ≤ c') {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : interceptHull f c q ≤ interceptHull f c' q :=
  csInf_le_csInf (bddBelow_interceptHull hq) ((interceptMajorants_nonempty hf c').image _)
    (image_mono fun _ hab => ⟨hcc.trans hab.1, hab.2⟩)

private lemma cons_valueLaw' (e : ℝ → ℝ) (rr : Fin n → ℝ → ℝ) :
    (Fin.cons (valueLaw e) (fun i => valueLaw (rr i)) : Fin (n + 1) → Measure ℝ) =
      fun j => valueLaw ((Fin.cons e rr : Fin (n + 1) → ℝ → ℝ) j) := by
  funext j
  refine Fin.cases rfl (fun i => rfl) j

/-- **No feasible continuous raise at the capped lexicographic maximizer.** Under the Lemma 2
base-curve hypotheses and `IsLexMax r a r₀ x` with `r₀ ≥ 0`, if `(x k).1 < r k (a k)`, `c > g_k
0`, and `interceptHull g_k c` is continuous on `[0, 1]` (where `g_k = hullChop (r k) (a k) (x
k).1 (x k).2`), then there exists a finite price `p > 1` where replacing buyer `k` by
`interceptHull g_k c` gives expected `anonymousReceipt` strictly above `1`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, §4.3, Case I.1. -/
theorem exists_one_lt_integral_anonymousReceipt_of_raise_of_continuousOn
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hr₀ : 0 ≤ r₀) {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x) {k : Fin n}
    (hcap : (x k).1 < r k (a k)) {c : ℝ} (hc0 : hullChop (r k) (a k) (x k).1 (x k).2 0 < c)
    (hHcont : ContinuousOn (interceptHull (hullChop (r k) (a k) (x k).1 (x k).2) c) (Icc 0 1)) :
    ∃ p > 1, 1 < ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons (valueLaw fun q => (r₀ + ∑ i, (x i).2) * (1 - q))
        (fun i => valueLaw (Function.update (fun i => hullChop (r i) (a i) (x i).1 (x i).2) k
          (interceptHull (hullChop (r k) (a k) (x k).1 (x k).2) c) i)) :
        Fin (n + 1) → Measure ℝ) := by
  by_contra hno
  push Not at hno
  have hbox : ∀ i, r i 0 ≤ (x i).1 ∧ 0 ≤ (x i).2 ∧ (x i).2 ≤ (x i).1 ∧ (x i).1 ≤ r i (a i) :=
    fun i => ⟨(hmax.1.1.1 i).1, (hmax.1.1.1 i).2.1, (hmax.1.1.1 i).2.2, hmax.1.2 i⟩
  have hsh := fun i => hullChop_shape (hr i) (hc i) (h0 i) (ha i).1 (ha i).2 (hmono i) (hlin i)
    (hbox i).1 (hbox i).2.2.2 (hbox i).2.2.1
  obtain ⟨hgc, hgcont, hg0, hg0nn, hgmono, hglin⟩ := hsh k
  set g := hullChop (r k) (a k) (x k).1 (x k).2 with hgdef
  have hknot : interceptHull (r k) (x k).1 (a k) = r k (a k) :=
    interceptHull_apply_knot (hc k) (fun q hq => le_apply_knot (h0 k) (ha k).1 (ha k).2 (hmono k)
      (hlin k) hq)
      ⟨(ha k).1.le, (ha k).2.le⟩ (hbox k).2.2.2
  have hga : g (a k) = r k (a k) - (x k).2 := by
    rw [hgdef, hullChop_apply_knot _ (ha k).2, hknot]
  set c' := min c (g (a k)) with hc'def
  have hc'0 : g 0 < c' := lt_min hc0 (by rw [hg0, hga]; linarith)
  obtain ⟨⟨hHc', hHcont', hH0', -, -⟩, -⟩ := interceptHull_shape_of_le hgc hgcont hg0nn (ha k).1
    (ha k).2 hgmono hglin hc'0.le (min_le_right _ _)
  obtain ⟨p, hp, hlt⟩ := exists_one_lt_integral_anonymousReceipt_of_raise hr hc h0 ha hmono hlin
    hr₀ hmax hcap hc'0 (min_le_right _ _)
  have hle1 := hno p hp
  set b := r₀ + ∑ i, (x i).2 with hbdef
  have hb : 0 ≤ b := add_nonneg hr₀ (Finset.sum_nonneg fun i _ => (hbox i).2.1)
  set gs : Fin n → ℝ → ℝ := fun i => hullChop (r i) (a i) (x i).1 (x i).2 with hgs
  rw [cons_valueLaw'] at hlt hle1
  have hp' : ∀ (H : ℝ → ℝ), ConcaveOn ℝ (Icc 0 1) H → ContinuousOn H (Icc 0 1) → 0 ≤ H 0 →
      ∀ j, ConcaveOn ℝ (Icc 0 1)
        ((Fin.cons (fun q => b * (1 - q)) (Function.update gs k H) : Fin (n + 1) → ℝ → ℝ) j) ∧
      ContinuousOn
        ((Fin.cons (fun q => b * (1 - q)) (Function.update gs k H) : Fin (n + 1) → ℝ → ℝ) j)
        (Icc 0 1) ∧
      0 ≤ (Fin.cons (fun q => b * (1 - q)) (Function.update gs k H) : Fin (n + 1) → ℝ → ℝ) j 0 := by
    intro H hH hHc hH0 j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]
      exact ⟨concaveOn_mul_one_sub b, by fun_prop, by simpa using hb⟩
    · simp only [Fin.cons_succ]
      by_cases hik : i = k
      · rw [hik, Function.update_self]; exact ⟨hH, hHc, hH0⟩
      · rw [Function.update_of_ne hik]; exact ⟨(hsh i).1, (hsh i).2.1, (hsh i).2.2.2.1⟩
  have hH0 : 0 ≤ interceptHull g c 0 := hg0nn.trans (le_interceptHull hgcont ⟨le_rfl, zero_le_one⟩)
  have hA := hp' _ hHc' hHcont' hH0'
  have hB := hp' _ (concaveOn_interceptHull hgcont) hHcont hH0
  have hmon := integral_anonymousReceipt_mono (fun j => (hA j).1) (fun j => (hA j).2.1)
    (fun j => (hA j).2.2) (fun j => (hB j).1) (fun j => (hB j).2.1) (fun j q hq => by
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.cons_zero, le_refl]
      · simp only [Fin.cons_succ]
        by_cases hik : i = k
        · rw [hik, Function.update_self, Function.update_self]
          exact interceptHull_mono_c hgcont (min_le_left _ _) hq
        · rw [Function.update_of_ne hik, Function.update_of_ne hik]) (p := p) (by linarith)
  linarith

end MathlibExt.GameTheory.MechanismDesign.JQCompact
