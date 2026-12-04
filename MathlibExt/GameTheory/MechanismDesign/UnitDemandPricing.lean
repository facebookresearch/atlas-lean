/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VirtualWelfare
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Algorithmic pricing via virtual valuations

A seller posts item prices `p` to one unit-demand buyer whose values for the items are
independent, each with a regular distribution on a compact support. The buyer takes an item of
greatest nonnegative utility `vᵢ - pᵢ` (purchase at equality, ties broken for the seller), and
`R_p` is the expected price paid. Chawla, Hartline and Kleinberg (Theorem 14) price every item at
the inverse virtual valuation `rᵢ(ν)` of one virtual price `ν = max(0, ν₁/₂)`, where `ν₁/₂`
leaves the buyer without an item with probability one half, and show that this earns at least a
third of the revenue of every item-price vector.

The proof bounds every pricing directly rather than through Myerson's optimal auction: by
conditioning on the other values, the revenue of any real prices `q` is at most the expected
virtual surplus of the copies auction of `q` (the threshold-payment argument of Lemma 5); a
single virtual price `ν ≥ 0` posted by cutoffs `p` bounds that surplus by
`∑ᵢ pᵢ P(vᵢ ≥ pᵢ) + ν χ(p)` (Corollary 6 and Lemma 9). Lemma 8 gives
`χ(p) ∑ᵢ pᵢ P(vᵢ ≥ pᵢ) ≤ R_p` and Lemma 7 gives `ν (1 - χ(p)) ≤ R_p`, so at `χ(p) = 1/2` the two
terms are at most `2 R_p` and `R_p` (Lemma 12); at `ν = 0` with `χ(p) ≥ 1/2` the bound is
`2 R_p` (Lemma 13).

Scope. For half-no-sale calibration the finite item set is nonempty. Values are independent,
each on a bounded support `[aᵢ, bᵢ]` (the paper's ranges
`[ℓᵢ, hᵢ]`; unbounded supports are not covered), with a density that is integrable on the
support and positive on its interior, and a virtual valuation nondecreasing on the interior.
The endpoints are null and unconstrained: the density may vanish there and the virtual
valuation may tend to `-∞` at `aᵢ` (as for `F t = t²`). Regularity makes the density continuous
off a countable set, which is all the single-bidder identity `∫_t^b φ f = t (1 - F t)` needs.
In a nonempty market a flat virtual valuation can make `ν ↦ χ(r(ν))` jump over `1/2`. In that
case the paper's `ν₁/₂` does not exist. Cutoffs chosen inside the flat piece attain `χ = 1/2`
(`exists_cutoff_noSaleProb_eq_half`) and give the factor three. If the item set is nonempty and
each virtual valuation is strictly increasing on its support interior, `ν₁/₂` exists for the
ordinary inverse. The buyer purchases at zero utility and breaks ties in the seller's favor
(paper, footnote 2).

## Main results

* `RegularValues.expectedRevenue_le_copies`: the copies bound, for every real price vector.
* `RegularValues.integral_copies_le_of_cutoff`, `RegularValues.noSaleProb_mul_sum_le`
  (Lemma 8), `RegularValues.mul_one_sub_noSaleProb_le` (Lemma 7).
* `RegularValues.expectedRevenue_le_three_mul_reservePrice`: Theorem 14; `chk_theorem14` adds
  the paper's nonnegative values.
* `RegularValues.expectedRevenue_le_three_mul_of_cutoff_half` and
  `RegularValues.exists_cutoff_noSaleProb_eq_half`: Theorem 14 with a generalized inverse for
  a nonempty finite item set. On an empty market every pricing has zero revenue.
* `RegularValues.exists_half_and_three_mul_of_strictMono`: for a nonempty item set, `ν₁/₂`
  exists when virtual valuations are strictly increasing on the support interiors.

## References

* S. Chawla, J. D. Hartline, R. Kleinberg, *Algorithmic pricing via virtual valuations*,
  arXiv:0808.1671v1 (2008), §§2–3.1, Lemmas 5–13 and Theorem 14.
* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73.
-/

namespace MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing

open MeasureTheory Set Function
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

/-! ### The buyer's choice -/

section Choice

variable {ι : Type*} [LinearOrder ι]

/-- **The buyer's choice.** Facing item prices `p`, a unit-demand buyer with values `v` buys
item `i`: its utility `v i - p i` is nonnegative (purchase at equality), no item gives more
utility, and among the utility maximizers the seller's tie-break picks the highest price,
then the least index. -/
def Chooses (p v : ι → ℝ) (i : ι) : Prop :=
  p i ≤ v i ∧ ∀ j, j ≠ i → (v j - p j < v i - p i ∨
    (v j - p j = v i - p i ∧ (p j < p i ∨ (p j = p i ∧ i < j))))

theorem Chooses.utility_nonneg {p v : ι → ℝ} {i : ι} (h : Chooses p v i) : 0 ≤ v i - p i :=
  sub_nonneg.mpr h.1

theorem Chooses.utility_le {p v : ι → ℝ} {i : ι} (h : Chooses p v i) (j : ι) :
    v j - p j ≤ v i - p i := by
  by_cases hj : j = i
  · rw [hj]
  · rcases h.2 j hj with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le

theorem Chooses.price_le_of_utility_eq {p v : ι → ℝ} {i j : ι} (h : Chooses p v i)
    (hu : v j - p j = v i - p i) : p j ≤ p i := by
  by_cases hj : j = i
  · rw [hj]
  · rcases h.2 j hj with h1 | ⟨_, h2 | ⟨h2, _⟩⟩
    · exact absurd hu h1.ne
    · exact h2.le
    · exact h2.le

theorem Chooses.unique {p v : ι → ℝ} {i j : ι} (hi : Chooses p v i) (hj : Chooses p v j) :
    i = j := by
  by_contra hne
  rcases hi.2 j (Ne.symm hne) with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;>
  rcases hj.2 i hne with g1 | ⟨g1, g2 | ⟨g2, g3⟩⟩ <;>
  first | linarith | exact absurd (h3.trans g3) (lt_irrefl _)

/-- Some item is affordable exactly when the buyer buys one. -/
theorem exists_chooses [Finite ι] {p v : ι → ℝ} (h : ∃ j, p j ≤ v j) :
    ∃ i, Chooses p v i := by
  have := Fintype.ofFinite ι
  obtain ⟨j₀, hj₀⟩ := h
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun k => toLex (v k - p k, toLex (p k, OrderDual.toDual k))) ⟨j₀, Finset.mem_univ _⟩
  have key : ∀ j, j ≠ i → v j - p j < v i - p i ∨
      (v j - p j = v i - p i ∧ (p j < p i ∨ (p j = p i ∧ i < j))) := by
    intro j hj
    have hle := hi j (Finset.mem_univ _)
    have hne : toLex (v j - p j, toLex (p j, OrderDual.toDual j)) ≠
        toLex (v i - p i, toLex (p i, OrderDual.toDual i)) := by
      intro heq
      apply hj
      have := congrArg (fun x => (ofLex (ofLex x).2).2) heq
      simpa using this
    have hlt := lt_of_le_of_ne hle hne
    rw [Prod.Lex.toLex_lt_toLex] at hlt
    rcases hlt with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex] at h2
      rcases h2 with h3 | ⟨h3, h4⟩
      · exact Or.inl h3
      · exact Or.inr ⟨h3, by simpa using h4⟩
  refine ⟨i, ?_, key⟩
  by_cases hji : j₀ = i
  · rw [← hji]; exact hj₀
  · have : v j₀ - p j₀ ≤ v i - p i := by
      rcases key j₀ hji with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le
    linarith

/-- The item set of strict, affordable utility maximization: item `i` alone gives the buyer
strictly positive and strictly the greatest utility. Different items give disjoint sets. -/
def StrictlyBest (p v : ι → ℝ) (i : ι) : Prop :=
  0 < v i - p i ∧ ∀ j, j ≠ i → v j - p j < v i - p i

theorem StrictlyBest.chooses {p v : ι → ℝ} {i : ι} (h : StrictlyBest p v i) :
    Chooses p v i :=
  ⟨by linarith [h.1], fun j hj => Or.inl (h.2 j hj)⟩

theorem StrictlyBest.unique {p v : ι → ℝ} {i j : ι} (hi : StrictlyBest p v i)
    (hj : StrictlyBest p v j) : i = j :=
  hi.chooses.unique hj.chooses

/-- **Pricing revenue at a value profile.** The price of the item the buyer chooses, or `0` if
the buyer buys nothing. -/
noncomputable def revenue [Fintype ι] (p v : ι → ℝ) : ℝ :=
  ∑ i, {w | Chooses p w i}.indicator (fun _ => p i) v

theorem revenue_eq_of_chooses [Fintype ι] {p v : ι → ℝ} {i : ι} (h : Chooses p v i) :
    revenue p v = p i := by
  unfold revenue
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem (show v ∈ {w | Chooses p w i} from h)]
  · intro j _ hji
    rw [Set.indicator_of_notMem]
    intro hj
    exact hji (Chooses.unique hj h)
  · simp

theorem revenue_eq_zero_of_forall_lt [Fintype ι] {p v : ι → ℝ} (h : ∀ i, v i < p i) :
    revenue p v = 0 := by
  unfold revenue
  refine Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem ?_ _
  intro hi
  exact absurd hi.1 (not_le.mpr (h i))

theorem revenue_nonneg [Fintype ι] {p v : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : 0 ≤ revenue p v := by
  by_cases h : ∃ j, p j ≤ v j
  · obtain ⟨i, hi⟩ := exists_chooses h
    rw [revenue_eq_of_chooses hi]; exact hp i
  · push Not at h
    rw [revenue_eq_zero_of_forall_lt h]

theorem measurableSet_chooses [Finite ι] (p : ι → ℝ) (i : ι) :
    MeasurableSet {v : ι → ℝ | Chooses p v i} := by
  have hu : ∀ k, Measurable fun v : ι → ℝ => v k - p k := fun k =>
    (measurable_pi_apply k).sub_const _
  have h1 : MeasurableSet {v : ι → ℝ | p i ≤ v i} :=
    measurableSet_le measurable_const (measurable_pi_apply i)
  have h2 : ∀ j, MeasurableSet {v : ι → ℝ | j ≠ i → (v j - p j < v i - p i ∨
      (v j - p j = v i - p i ∧ (p j < p i ∨ (p j = p i ∧ i < j))))} := by
    intro j
    by_cases hj : j ≠ i
    · have hm : MeasurableSet {v : ι → ℝ | v j - p j < v i - p i ∨
          (v j - p j = v i - p i ∧ (p j < p i ∨ (p j = p i ∧ i < j)))} := by
        rw [ofPred_or, ofPred_and]
        refine (measurableSet_lt (hu j) (hu i)).union
          ((measurableSet_eq_fun (hu j) (hu i)).inter ?_)
        by_cases hc : p j < p i ∨ (p j = p i ∧ i < j)
        · simp [hc]
        · simp [hc]
      convert hm using 2 with v
      simp [hj]
    · simp [hj]
  have : {v : ι → ℝ | Chooses p v i} = {v | p i ≤ v i} ∩ ⋂ j, {v : ι → ℝ | j ≠ i →
      (v j - p j < v i - p i ∨
        (v j - p j = v i - p i ∧ (p j < p i ∨ (p j = p i ∧ i < j))))} := by
    ext v; simp [Chooses]
  rw [this]
  exact h1.inter (MeasurableSet.iInter h2)

theorem measurableSet_strictlyBest [Finite ι] (p : ι → ℝ) (i : ι) :
    MeasurableSet {v : ι → ℝ | StrictlyBest p v i} := by
  have hu : ∀ k, Measurable fun v : ι → ℝ => v k - p k := fun k =>
    (measurable_pi_apply k).sub_const _
  have : {v : ι → ℝ | StrictlyBest p v i} = {v | 0 < v i - p i} ∩
      ⋂ j, {v : ι → ℝ | j ≠ i → v j - p j < v i - p i} := by
    ext v; simp [StrictlyBest]
  rw [this]
  refine (measurableSet_lt measurable_const (hu i)).inter (MeasurableSet.iInter fun j => ?_)
  by_cases hj : j ≠ i
  · simpa [hj] using measurableSet_lt (hu j) (hu i)
  · simp [hj]

theorem measurable_revenue [Fintype ι] (p : ι → ℝ) : Measurable (revenue p) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator (measurableSet_chooses p i))

end Choice

/-! ### Independent regular values -/

section Values

variable {ι : Type*} {f : ι → ℝ → ℝ} {a b : ι → ℝ}

/-- **Independent regular values** (CHK 2008, §2). Item `i`'s value is absolutely continuous
on a bounded support `[a i, b i]`, `a i < b i`, with a density `f i` that is integrable on the
support, positive on its interior `(a i, b i)`, with `∫ f i = 1`, and whose virtual valuation
`t - (1 - F t) / f t` is nondecreasing on the interior (Definition 4). Nothing is assumed at the
two endpoints, which are null: the density may vanish or jump there, and the virtual valuation
may tend to `-∞` at `a i` (as for `F t = t²` on `[0, 1]`). The density need not be continuous:
regularity forces continuity only off a countable set. Unbounded supports are not covered (the
paper's ranges `[ℓᵢ, hᵢ]` are bounded). The joint law is the product `Measure.pi (valueLaw f a b)`.
The paper's values are nonnegative (`0 ≤ a i`); no result needs that, so it is a hypothesis
only of `chk_theorem14`. -/
structure RegularValues (f : ι → ℝ → ℝ) (a b : ι → ℝ) : Prop where
  lt : ∀ i, a i < b i
  integrableOn : ∀ i, IntegrableOn (f i) (Icc (a i) (b i))
  pos : ∀ i, ∀ t ∈ Ioo (a i) (b i), 0 < f i t
  one : ∀ i, ∫ t in a i..b i, f i t = 1
  regular : ∀ i, MonotoneOn (virtualValue (f i) (a i) (b i) (one i)) (Ioo (a i) (b i))

namespace RegularValues

variable (h : RegularValues f a b)
include h

/-- The virtual valuation of item `i`. -/
noncomputable abbrev virtual (i : ι) : ℝ → ℝ := virtualValue (f i) (a i) (b i) (h.one i)

theorem intervalIntegrable (i : ι) {c d : ℝ} (hc : a i ≤ c) (hcd : c ≤ d) (hd : d ≤ b i) :
    IntervalIntegrable (f i) volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
  exact (h.integrableOn i).mono_set (Icc_subset_Icc hc hd)

/-- The distribution function `Fᵢ(t) = ∫_{aᵢ}^t fᵢ` is continuous on the support. -/
theorem continuousOn_cdf (i : ι) :
    ContinuousOn (fun s => ∫ u in a i..s, f i u) (Icc (a i) (b i)) := by
  have hInt : IntegrableOn (f i) (uIcc (a i) (b i)) volume := by
    rw [uIcc_of_le (h.lt i).le]; exact h.integrableOn i
  have h' := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := f i)
    (a := a i) (b := b i) hInt
  rwa [uIcc_of_le (h.lt i).le] at h'

omit h in
/-- Almost every point of the support is interior. -/
theorem ae_restrict_mem_Ioo (i : ι) :
    ∀ᵐ s ∂(volume.restrict (Icc (a i) (b i))), s ∈ Ioo (a i) (b i) := by
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ ({a i, b i} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp ((Set.toFinite _).measure_zero _)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with s hs hs'
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hs'
  exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hs'.1), lt_of_le_of_ne hs.2 hs'.2⟩

theorem isProbabilityMeasure (i : ι) : IsProbabilityMeasure (valueLaw f a b i) := by
  refine ⟨?_⟩
  unfold valueLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (a i) (b i))] (f i) := by
    filter_upwards [ae_restrict_mem_Ioo i] with t ht using (h.pos i t ht).le
  rw [← ofReal_integral_eq_lintegral_ofReal (h.integrableOn i) hnn]
  have hIcc : (∫ t in Icc (a i) (b i), f i t ∂volume) = ∫ t in a i..b i, f i t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (h.lt i).le]
  rw [hIcc, h.one i, ENNReal.ofReal_one]

/-- Integrals against a value law are interval integrals against its density. -/
theorem integral_valueLaw (i : ι) (g : ℝ → ℝ) :
    ∫ s, g s ∂(valueLaw f a b i) = ∫ s in a i..b i, g s * f i s := by
  have hAE : AEMeasurable (fun t => ENNReal.ofReal (f i t))
      (volume.restrict (Icc (a i) (b i))) :=
    (h.integrableOn i).aemeasurable.ennreal_ofReal
  have htop : ∀ᵐ s ∂(volume.restrict (Icc (a i) (b i))), ENNReal.ofReal (f i s) < ⊤ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  unfold valueLaw
  rw [integral_withDensity_eq_integral_toReal_smul₀ hAE htop]
  have hae : ∀ᵐ s ∂(volume.restrict (Icc (a i) (b i))),
      (ENNReal.ofReal (f i s)).toReal • g s = g s * f i s := by
    filter_upwards [ae_restrict_mem_Ioo i] with s hs
    rw [ENNReal.toReal_ofReal (h.pos i s hs).le, smul_eq_mul, mul_comm]
  have hIcc : (∫ s in Icc (a i) (b i), g s * f i s ∂volume) =
      ∫ s in a i..b i, g s * f i s := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (h.lt i).le]
  exact (integral_congr_ae hae).trans hIcc

/-- Integrals of `g 1{v > t}` against a value law, `t` in the support. -/
theorem integral_valueLaw_indicator_Ioi (i : ι) (g : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Icc (a i) (b i)) :
    ∫ s, (Ioi t).indicator g s ∂(valueLaw f a b i) = ∫ s in t..b i, g s * f i s := by
  rw [h.integral_valueLaw i, intervalIntegral.integral_of_le (h.lt i).le,
    intervalIntegral.integral_of_le ht.2]
  have hfun : (fun s => (Ioi t).indicator g s * f i s) =
      (Ioi t).indicator (fun s => g s * f i s) := by
    funext s; exact (indicator_mul_left _ _ _).symm
  have hset : Ioc (a i) (b i) ∩ Ioi t = Ioc t (b i) := by
    ext s
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨ht.1.trans_lt h3, h2⟩, h3⟩
  rw [hfun, setIntegral_indicator measurableSet_Ioi, hset]

omit h in
/-- Value laws have no atoms. -/
theorem valueLaw_singleton (i : ι) (t : ℝ) : valueLaw f a b i {t} = 0 := by
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply (measurableSet_singleton t)]
  exact measure_mono_null inter_subset_left Real.volume_singleton

omit h in
/-- Value laws live on their support. -/
theorem valueLaw_compl_Icc (i : ι) : valueLaw f a b i (Icc (a i) (b i))ᶜ = 0 := by
  have h0 : (volume.restrict (Icc (a i) (b i))) (Icc (a i) (b i))ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  exact withDensity_absolutelyContinuous (volume.restrict (Icc (a i) (b i)))
    (fun t => ENNReal.ofReal (f i t)) h0

omit h in
theorem valueLaw_Ici_eq_Ioi (i : ι) (t : ℝ) :
    valueLaw f a b i (Ici t) = valueLaw f a b i (Ioi t) := by
  refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
  calc valueLaw f a b i (Ici t) = valueLaw f a b i ({t} ∪ Ioi t) := by
        rw [← insert_eq, insert_Ioi]
    _ ≤ valueLaw f a b i {t} + valueLaw f a b i (Ioi t) := measure_union_le _ _
    _ = valueLaw f a b i (Ioi t) := by rw [valueLaw_singleton, zero_add]

omit h in
/-- Values lie in the interior of the support almost surely. -/
theorem ae_valueLaw_mem_Ioo (i : ι) : ∀ᵐ s ∂(valueLaw f a b i), s ∈ Ioo (a i) (b i) := by
  have h1 : ∀ᵐ s ∂(valueLaw f a b i), s ∈ Icc (a i) (b i) := by
    rw [ae_iff]; exact valueLaw_compl_Icc i
  have h2 : ∀ᵐ s ∂(valueLaw f a b i), s ≠ a i := by
    rw [ae_iff]; simpa using valueLaw_singleton i (a i)
  have h3 : ∀ᵐ s ∂(valueLaw f a b i), s ≠ b i := by
    rw [ae_iff]; simpa using valueLaw_singleton i (b i)
  filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
  exact ⟨lt_of_le_of_ne hs1.1 (Ne.symm hs2), lt_of_le_of_ne hs1.2 hs3⟩

/-- `1 - Fᵢ(t) = ∫_t^{bᵢ} fᵢ` on the support. -/
theorem one_sub_cdf (i : ι) {t : ℝ} (ht : t ∈ Icc (a i) (b i)) :
    1 - ∫ s in a i..t, f i s = ∫ s in t..b i, f i s := by
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable i le_rfl ht.1 ht.2) (h.intervalIntegrable i ht.1 ht.2 le_rfl)
  rw [h.one i] at h3
  linarith

/-- **Tail probability.** `P(vᵢ > t) = 1 - Fᵢ(t)` on the support. -/
theorem valueLaw_Ioi_toReal (i : ι) {t : ℝ} (ht : t ∈ Icc (a i) (b i)) :
    (valueLaw f a b i (Ioi t)).toReal = 1 - ∫ s in a i..t, f i s := by
  have := h.isProbabilityMeasure i
  rw [← measureReal_def, ← integral_indicator_one measurableSet_Ioi,
    h.integral_valueLaw_indicator_Ioi i _ ht, h.one_sub_cdf i ht]
  simp only [Pi.one_apply, one_mul]

theorem valueLaw_Ioi_of_lt (i : ι) {t : ℝ} (ht : t < a i) : valueLaw f a b i (Ioi t) = 1 := by
  have := h.isProbabilityMeasure i
  rw [← prob_compl_eq_zero_iff measurableSet_Ioi, compl_Ioi]
  refine measure_mono_null (fun s hs => ?_) (valueLaw_compl_Icc i)
  exact fun hs' => absurd (lt_of_le_of_lt hs ht) (not_lt.mpr hs'.1)

omit h in
theorem valueLaw_Ioi_of_le (i : ι) {t : ℝ} (ht : b i ≤ t) : valueLaw f a b i (Ioi t) = 0 :=
  measure_mono_null (show Ioi t ⊆ (Icc (a i) (b i))ᶜ from fun _ hs hs' =>
    absurd (lt_of_le_of_lt ht hs) (not_lt.mpr hs'.2)) (valueLaw_compl_Icc i)

/-- On each closed subinterval `[c, d]` of the interior, `φᵢ ∘ projIcc c d` is monotone on the
whole line. -/
theorem monotone_virtual_projIcc (i : ι) {c d : ℝ} (hcd : c ≤ d) (hc : a i < c) (hd : d < b i) :
    Monotone fun x => h.virtual i (projIcc c d hcd x) := fun x y hxy =>
  h.regular i ⟨hc.trans_le (projIcc c d hcd x).2.1, ((projIcc c d hcd x).2.2).trans_lt hd⟩
    ⟨hc.trans_le (projIcc c d hcd y).2.1, ((projIcc c d hcd y).2.2).trans_lt hd⟩
    (monotone_projIcc hcd hxy)

/-- Under regularity the density is continuous wherever the virtual valuation is, inside the
support: there `fᵢ = (1 - Fᵢ) / (t - φᵢ)`, with `1 - Fᵢ > 0` below `bᵢ`. The virtual valuation
is monotone on the interior, so the density has only countably many discontinuities there. -/
theorem countable_not_continuousAt_density (i : ι) :
    ({x | ¬ ContinuousAt (f i) x} ∩ Ioo (a i) (b i)).Countable := by
  have hab := h.lt i
  set δ : ℕ → ℝ := fun n => (b i - a i) / (n + 3) with hδ
  have hδpos : ∀ n : ℕ, 0 < δ n := fun n => div_pos (by linarith) (by positivity)
  have hδlt : ∀ n : ℕ, δ n < (b i - a i) / 2 := fun n => by
    simp only [hδ]
    exact div_lt_div_of_pos_left (by linarith) two_pos (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hcd : ∀ n : ℕ, a i + δ n ≤ b i - δ n := fun n => by linarith [hδlt n]
  set ψ : ℕ → ℝ → ℝ := fun n x => h.virtual i (projIcc (a i + δ n) (b i - δ n) (hcd n) x)
  refine (Set.countable_iUnion fun n =>
    (h.monotone_virtual_projIcc i (hcd n) (by linarith [hδpos n]) (by linarith [hδpos n])
      ).countable_not_continuousAt).mono ?_
  rintro x ⟨hfx, hx⟩
  -- an index whose subinterval contains `x` in its interior
  obtain ⟨n, hn⟩ := exists_nat_gt ((b i - a i) / min (x - a i) (b i - x))
  have hmin : 0 < min (x - a i) (b i - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  have hδn : δ n < min (x - a i) (b i - x) := by
    simp only [hδ]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hmin] at hn
    nlinarith
  have hxn : x ∈ Ioo (a i + δ n) (b i - δ n) :=
    ⟨by linarith [min_le_left (x - a i) (b i - x)], by linarith [min_le_right (x - a i) (b i - x)]⟩
  simp only [mem_iUnion, mem_ofPred_eq]
  refine ⟨n, fun hψ => hfx ?_⟩
  have hφ : ContinuousAt (h.virtual i) x := by
    refine hψ.congr ?_
    filter_upwards [Ioo_mem_nhds hxn.1 hxn.2] with y hy
    simp only [projIcc_of_mem _ (Ioo_subset_Icc_self hy)]
  have hpos : ∀ y ∈ Ioo (a i) (b i), 0 < 1 - ∫ s in a i..y, f i s := by
    intro y hy
    rw [h.one_sub_cdf i (Ioo_subset_Icc_self hy)]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (h.intervalIntegrable i hy.1.le hy.2.le le_rfl)
      (fun u hu => h.pos i u ⟨hy.1.trans hu.1, hu.2⟩) hy.2
  have hform : ∀ y ∈ Ioo (a i) (b i),
      h.virtual i y = y - (1 - ∫ s in a i..y, f i s) / f i y := fun y _ => rfl
  have heq : (fun y => (1 - ∫ s in a i..y, f i s) / (y - h.virtual i y)) =ᶠ[nhds x] f i := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hfy := h.pos i y hy
    have hne := (hpos y hy).ne'
    rw [hform y hy, sub_sub_cancel]
    field_simp
  refine ContinuousAt.congr ?_ heq
  have hF : ContinuousAt (fun y => ∫ s in a i..y, f i s) x :=
    (h.continuousOn_cdf i).continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hden : x - h.virtual i x ≠ 0 := by
    rw [hform x hx, sub_sub_cancel]
    exact (div_pos (hpos x hx) (h.pos i x hx)).ne'
  exact (continuousAt_const.sub hF).div (continuousAt_id.sub hφ) hden

/-- **Virtual surplus above a price.** `∫_t^{bᵢ} φᵢ fᵢ = t (1 - Fᵢ(t))` for `t` in the support:
the posted price `t` earns its expected virtual surplus. Proved by the fundamental theorem of
calculus for `s (Fᵢ(s) - 1)` off the countable set where the density is discontinuous. -/
theorem integral_virtual_mul_density (i : ι) {t : ℝ} (ht : t ∈ Icc (a i) (b i)) :
    ∫ s in t..b i, h.virtual i s * f i s = t * (1 - ∫ s in a i..t, f i s) := by
  set F : ℝ → ℝ := fun x => ∫ s in a i..x, f i s with hF
  have hcongr : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ uIoc t (b i) →
      h.virtual i s * f i s = (F s - 1) + s * f i s := by
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ b i := by
      rw [ae_iff]; simp
    filter_upwards [hne] with s hsb hs
    rw [uIoc_of_le ht.2] at hs
    have hsI : s ∈ Ioo (a i) (b i) := ⟨ht.1.trans_lt hs.1, lt_of_le_of_ne hs.2 hsb⟩
    simp only [virtual]
    rw [virtualValue_mul_density (h.one i) (h.pos i s hsI).ne']
    simp only [hF]; ring
  rw [intervalIntegral.integral_congr_ae hcongr]
  have hFc : ContinuousOn F (Icc t (b i)) :=
    (h.continuousOn_cdf i).mono (Icc_subset_Icc ht.1 le_rfl)
  have hderiv : ∀ x ∈ Ioo t (b i) \ ({x | ¬ ContinuousAt (f i) x} ∩ Ioo (a i) (b i)),
      HasDerivAt (fun s => s * (F s - 1)) ((F x - 1) + x * f i x) x := by
    rintro x ⟨hx, hxc⟩
    have hxab : x ∈ Ioo (a i) (b i) := ⟨ht.1.trans_lt hx.1, hx.2⟩
    have hcont : ContinuousAt (f i) x := by
      by_contra hc; exact hxc ⟨hc, hxab⟩
    have hFd : HasDerivAt F (f i x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (h.intervalIntegrable i le_rfl hxab.1.le hxab.2.le)
        ⟨Ioo (a i) (b i), Ioo_mem_nhds hxab.1 hxab.2,
          ((h.integrableOn i).mono_set Ioo_subset_Icc_self).aestronglyMeasurable⟩ hcont
    have := HasDerivAt.mul (hasDerivAt_id' x) (hFd.sub_const 1)
    convert this using 1; ring
  have hint : IntervalIntegrable (fun x => (F x - 1) + x * f i x) volume t (b i) := by
    refine IntervalIntegrable.add ?_ ?_
    · exact (hFc.sub continuousOn_const).intervalIntegrable_of_Icc ht.2
    · exact (h.intervalIntegrable i ht.1 ht.2 le_rfl).continuousOn_mul
        (by rw [uIcc_of_le ht.2]; exact continuousOn_id)
  rw [integral_eq_of_hasDerivAt_off_countable_of_le _ _ ht.2
    (h.countable_not_continuousAt_density i)
    (continuousOn_id.mul (hFc.sub continuousOn_const)) hderiv hint]
  simp only [Pi.mul_apply, Pi.sub_apply, id_eq, hF, h.one i]
  ring

/-- **Virtual revenue of a posted price.** `E[φᵢ(vᵢ) 1{vᵢ > t}]` in closed form: it is
`t · P(vᵢ > t)` for `t ≥ a i` and `a i` for `t < a i`. -/
theorem integral_indicator_Ioi_virtual (i : ι) (t : ℝ) :
    ∫ s, (Ioi t).indicator (h.virtual i) s ∂(valueLaw f a b i) =
      if t < a i then a i else t * (valueLaw f a b i (Ioi t)).toReal := by
  have hab := h.lt i
  have hmain : ∀ u ∈ Icc (a i) (b i), ∫ s, (Ioi u).indicator (h.virtual i) s ∂(valueLaw f a b i)
      = u * (valueLaw f a b i (Ioi u)).toReal := fun u hu => by
    rw [h.integral_valueLaw_indicator_Ioi i _ hu, h.integral_virtual_mul_density i hu,
      h.valueLaw_Ioi_toReal i hu]
  have hsupp : ∀ᵐ s ∂(valueLaw f a b i), s ∈ Icc (a i) (b i) ∧ s ≠ a i := by
    have h1 : ∀ᵐ s ∂(valueLaw f a b i), s ∈ Icc (a i) (b i) := by
      rw [ae_iff]; exact valueLaw_compl_Icc i
    have h2 : ∀ᵐ s ∂(valueLaw f a b i), s ≠ a i := by
      rw [ae_iff]; simpa using valueLaw_singleton i (a i)
    filter_upwards [h1, h2] with s hs1 hs2 using ⟨hs1, hs2⟩
  by_cases hta : t < a i
  · simp only [hta, ↓reduceIte]
    have hae : (Ioi t).indicator (h.virtual i) =ᵐ[valueLaw f a b i]
        (Ioi (a i)).indicator (h.virtual i) := by
      filter_upwards [hsupp] with s hs
      have h1 : t < s := hta.trans_le hs.1.1
      have h2 : a i < s := lt_of_le_of_ne hs.1.1 (Ne.symm hs.2)
      simp [Set.indicator, h1, h2]
    rw [integral_congr_ae hae, hmain (a i) ⟨le_rfl, hab.le⟩,
      h.valueLaw_Ioi_toReal i ⟨le_rfl, hab.le⟩, intervalIntegral.integral_same]
    ring
  · simp only [hta, ↓reduceIte]
    by_cases htb : t ≤ b i
    · exact hmain t ⟨not_lt.mp hta, htb⟩
    · have hae : (Ioi t).indicator (h.virtual i) =ᵐ[valueLaw f a b i] fun _ => 0 := by
        filter_upwards [hsupp] with s hs
        have : ¬ t < s := not_lt.mpr (hs.1.2.trans (not_le.mp htb).le)
        simp [Set.indicator, this]
      rw [integral_congr_ae hae, valueLaw_Ioi_of_le i (not_le.mp htb).le]
      simp

/-- `t · P(vᵢ > t) ≤ E[φᵢ(vᵢ) 1{vᵢ > t}]` for every real `t`. -/
theorem mul_tail_le_integral_virtual (i : ι) (t : ℝ) :
    t * (valueLaw f a b i (Ioi t)).toReal ≤
      ∫ s, (Ioi t).indicator (h.virtual i) s ∂(valueLaw f a b i) := by
  rw [h.integral_indicator_Ioi_virtual i t]
  split_ifs with hta
  · rw [h.valueLaw_Ioi_of_lt i hta, ENNReal.toReal_one, mul_one]; exact hta.le
  · exact le_rfl

/-- `E[φᵢ(vᵢ) 1{vᵢ ≥ p}] = p · P(vᵢ ≥ p)` for every price `p ≥ a i`. -/
theorem integral_indicator_Ici_virtual (i : ι) {p : ℝ} (hp : a i ≤ p) :
    ∫ s, (Ici p).indicator (h.virtual i) s ∂(valueLaw f a b i) =
      p * (valueLaw f a b i (Ici p)).toReal := by
  have hae : (Ici p).indicator (h.virtual i) =ᵐ[valueLaw f a b i]
      (Ioi p).indicator (h.virtual i) := by
    have hne : ∀ᵐ s ∂(valueLaw f a b i), s ≠ p := by
      rw [ae_iff]; simpa using valueLaw_singleton i p
    filter_upwards [hne] with s hs
    by_cases hps : p < s
    · simp [Set.indicator, hps, hps.le]
    · have : ¬ p ≤ s := fun hle => hps (lt_of_le_of_ne hle (Ne.symm hs))
      simp [Set.indicator, hps, this]
  rw [integral_congr_ae hae, h.integral_indicator_Ioi_virtual i p, valueLaw_Ici_eq_Ioi]
  simp only [show ¬ p < a i from not_lt.mpr hp, ↓reduceIte]

end RegularValues

end Values

/-! ### Expected revenue and the copies bound -/

section Pricing

variable {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {a b : ι → ℝ}

/-- **Expected pricing revenue** `R_p` (CHK 2008, §2): the expected price of the item the buyer
actually chooses, values drawn from the product of the value laws. -/
noncomputable def expectedRevenue [LinearOrder ι] (f : ι → ℝ → ℝ) (a b : ι → ℝ)
    (p : ι → ℝ) : ℝ :=
  ∫ v, revenue p v ∂(Measure.pi (valueLaw f a b))

/-- **No-sale probability** `χ(p) = P(vᵢ < pᵢ for all i)` (CHK 2008, §2). -/
noncomputable def noSaleProb (f : ι → ℝ → ℝ) (a b : ι → ℝ) (p : ι → ℝ) : ℝ :=
  (Measure.pi (valueLaw f a b) {v | ∀ i, v i < p i}).toReal

/-- **Acceptance probability** `qᵢ = P(vᵢ ≥ t)` of item `i` at price `t`. -/
noncomputable def acceptProb (f : ι → ℝ → ℝ) (a b : ι → ℝ) (i : ι) (t : ℝ) : ℝ :=
  (valueLaw f a b i (Ici t)).toReal

/-- **Virtual surplus of the copies auction of a pricing.** For prices `q`, the single-item
auction with one bidder per item that sells to the bidder whose value beats its price by the
strictly largest positive margin (CHK 2008, proof of Lemma 5, ties discarded); its virtual
surplus is the winner's virtual valuation, `0` without a winner. -/
noncomputable def copiesVirtualSurplus (h : RegularValues f a b)
    (q v : ι → ℝ) : ℝ :=
  ∑ i, {w | StrictlyBest q w i}.indicator (fun w => h.virtual i (w i)) v

variable [DecidableEq ι]

/-- **Conditioning on the other coordinates.** Under a finite product of probability laws,
`E[g] = E_w[E_s[g(w with coordinate i set to s)]]`. -/
theorem integral_eq_integral_update (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (i : ι) {g : (ι → ℝ) → ℝ} (hg : Integrable g (Measure.pi ν)) :
    ∫ v, g v ∂(Measure.pi ν) = ∫ w, (∫ s, g (update w i s) ∂(ν i)) ∂(Measure.pi ν) := by
  have hmp := measurePreserving_update_pi ν i
  have hF : Integrable (fun p : (ι → ℝ) × ℝ => g (update p.1 i p.2))
      ((Measure.pi ν).prod (ν i)) :=
    hmp.integrable_comp_of_integrable hg
  have hfm : AEStronglyMeasurable g
      (((Measure.pi ν).prod (ν i)).map (fun p : (ι → ℝ) × ℝ => update p.1 i p.2)) := by
    rw [hmp.map_eq]; exact hg.aestronglyMeasurable
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hfm]
  exact integral_prod _ hF

theorem integrable_integral_update (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (i : ι) {g : (ι → ℝ) → ℝ} (hg : Integrable g (Measure.pi ν)) :
    Integrable (fun w => ∫ s, g (update w i s) ∂(ν i)) (Measure.pi ν) :=
  ((measurePreserving_update_pi ν i).integrable_comp_of_integrable hg).integral_prod_left

namespace RegularValues

variable (h : RegularValues f a b)
include h

omit [Fintype ι] [DecidableEq ι] in
/-- The virtual valuation is integrable against the value law, although it may be unbounded
near the bottom of the support: `φᵢ fᵢ = t fᵢ - (1 - Fᵢ)` there. -/
theorem integrable_virtual (i : ι) : Integrable (h.virtual i) (valueLaw f a b i) := by
  have hAE : AEMeasurable (fun t => (f i t).toNNReal) (volume.restrict (Icc (a i) (b i))) :=
    (h.integrableOn i).aemeasurable.real_toNNReal
  have hlaw : valueLaw f a b i = (volume.restrict (Icc (a i) (b i))).withDensity
      (fun t => (((f i t).toNNReal : NNReal) : ENNReal)) := rfl
  rw [hlaw, integrable_withDensity_iff_integrable_smul₀ hAE]
  have hint : IntegrableOn (fun t => t * f i t - (1 - ∫ s in a i..t, f i s))
      (Icc (a i) (b i)) :=
    (IntegrableOn.continuousOn_mul continuousOn_id (h.integrableOn i) isCompact_Icc).sub
      ((continuousOn_const.sub (h.continuousOn_cdf i)).integrableOn_Icc)
  refine Integrable.congr hint ?_
  filter_upwards [ae_restrict_mem_Ioo i] with t ht
  rw [NNReal.smul_def, Real.coe_toNNReal _ (h.pos i t ht).le, smul_eq_mul,
    show f i t * h.virtual i t = h.virtual i t * f i t from mul_comm _ _]
  exact (virtualValue_mul_density (h.one i) (h.pos i t ht).ne').symm

omit [DecidableEq ι] in
theorem integrable_virtual_eval (i : ι) :
    Integrable (fun v : ι → ℝ => h.virtual i (v i)) (Measure.pi (valueLaw f a b)) := by
  have := h.isProbabilityMeasure
  exact (measurePreserving_eval (valueLaw f a b) i).integrable_comp_of_integrable
    (h.integrable_virtual i)

variable [LinearOrder ι]

omit [DecidableEq ι] in
/-- **One item of the copies bound.** For arbitrary real prices `q`, the expected payment for
item `i` is at most the expected virtual valuation of copy `i` when it wins the copies auction.
Conditioning on the other values `w`, the buyer takes item `i` when `vᵢ` exceeds the threshold
`t = qᵢ + max(0, maxⱼ≠ᵢ (wⱼ - qⱼ)) ≥ qᵢ` (up to the null tie `vᵢ = t`), and
`t · P(vᵢ > t) ≤ E[φᵢ 1{vᵢ > t}]` (CHK 2008, proof of Lemma 5). -/
theorem integral_chooses_le (q : ι → ℝ) (i : ι) :
    ∫ v, {w | Chooses q w i}.indicator (fun _ => q i) v ∂(Measure.pi (valueLaw f a b)) ≤
      ∫ v, {w | StrictlyBest q w i}.indicator (fun w => h.virtual i (w i)) v
        ∂(Measure.pi (valueLaw f a b)) := by
  classical
  have := h.isProbabilityMeasure
  have hA : Integrable ({w | Chooses q w i}.indicator (fun _ => q i))
      (Measure.pi (valueLaw f a b)) :=
    (integrable_const (q i)).indicator (measurableSet_chooses q i)
  have hB : Integrable ({w | StrictlyBest q w i}.indicator (fun w => h.virtual i (w i)))
      (Measure.pi (valueLaw f a b)) :=
    (h.integrable_virtual_eval i).indicator (measurableSet_strictlyBest q i)
  rw [integral_eq_integral_update _ i hA, integral_eq_integral_update _ i hB]
  refine integral_mono (integrable_integral_update _ i hA) (integrable_integral_update _ i hB)
    fun w => ?_
  set m := (Finset.univ.erase i).fold max 0 (fun j => w j - q j) with hm
  have hm0 : 0 ≤ m := (Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)
  have hiff : ∀ s, StrictlyBest q (update w i s) i ↔ q i + m < s := by
    intro s
    have e : m < s - q i ↔ q i + m < s := by constructor <;> intro <;> linarith
    rw [← e, hm, Finset.fold_max_lt]
    simp only [StrictlyBest, update_self, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨h0, hj⟩
      exact ⟨h0, fun j hj' => by simpa [update_of_ne hj'] using hj j hj'⟩
    · rintro ⟨h0, hj⟩
      exact ⟨h0, fun j hj' => by simpa [update_of_ne hj'] using hj j hj'⟩
  have hB' : (fun s => {w | StrictlyBest q w i}.indicator (fun w => h.virtual i (w i))
      (update w i s)) = (Ioi (q i + m)).indicator (h.virtual i) := by
    funext s
    rw [Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, hiff, update_self]
  have hAset : MeasurableSet {s : ℝ | Chooses q (update w i s) i} :=
    measurable_update w (measurableSet_chooses q i)
  have hA' : (fun s => {v | Chooses q v i}.indicator (fun _ => q i) (update w i s)) =
      {s | Chooses q (update w i s) i}.indicator (fun _ => q i) := by
    funext s; rfl
  have hsub1 : Ioi (q i + m) ⊆ {s | Chooses q (update w i s) i} :=
    fun s hs => ((hiff s).mpr hs).chooses
  have hsub2 : {s | Chooses q (update w i s) i} ⊆ Ici (q i + m) := by
    intro s hs
    have h0 := hs.utility_nonneg
    simp only [update_self] at h0
    have hle : m ≤ s - q i := by
      rw [hm, Finset.fold_max_le]
      refine ⟨h0, fun j hj => ?_⟩
      have hu := hs.utility_le j
      rwa [update_self, update_of_ne (Finset.ne_of_mem_erase hj)] at hu
    change q i + m ≤ s
    linarith
  have hmeas : valueLaw f a b i {s | Chooses q (update w i s) i} =
      valueLaw f a b i (Ioi (q i + m)) :=
    le_antisymm ((measure_mono hsub2).trans_eq (valueLaw_Ici_eq_Ioi i _)) (measure_mono hsub1)
  rw [hA', hB', integral_indicator_const _ hAset, measureReal_def, hmeas, smul_eq_mul]
  calc (valueLaw f a b i (Ioi (q i + m))).toReal * q i
      ≤ (q i + m) * (valueLaw f a b i (Ioi (q i + m))).toReal := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
    _ ≤ _ := h.mul_tail_le_integral_virtual i _

omit [DecidableEq ι] in
/-- **Copies bound** (CHK 2008, Lemma 5, made explicit). For every real price vector `q`, the
expected pricing revenue is at most the expected virtual surplus of the copies auction of `q`.
This is proved from the actual buyer choice, not assumed. -/
theorem expectedRevenue_le_copies (q : ι → ℝ) :
    expectedRevenue f a b q ≤
      ∫ v, copiesVirtualSurplus h q v ∂(Measure.pi (valueLaw f a b)) := by
  classical
  have := h.isProbabilityMeasure
  unfold expectedRevenue copiesVirtualSurplus revenue
  rw [integral_finsetSum _ (fun i _ =>
      (integrable_const (q i)).indicator (measurableSet_chooses q i)),
    integral_finsetSum _ (fun i _ =>
      (h.integrable_virtual_eval i).indicator (measurableSet_strictlyBest q i))]
  exact Finset.sum_le_sum fun i _ => h.integral_chooses_le q i

end RegularValues

end Pricing

/-! ### Virtual cutoffs, the no-sale bounds, and the approximation -/

section Cutoff

variable {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {a b : ι → ℝ}

/-- **Virtual cutoff prices.** The price vector `p` posts the single virtual price `ν`: on the
interior of its support, item `i`'s virtual valuation is at most `ν` below `pᵢ` and at least `ν`
above `pᵢ` (CHK 2008, §2: `pᵢ = rᵢ(ν) = φᵢ⁻¹(ν)`; the point `pᵢ` and the endpoints are null).
Moreover
`pᵢ ≥ aᵢ` and `pᵢ ≥ ν` (Fact 4 for the inverse; prices below the support are not virtual
thresholds). -/
structure IsVirtualCutoff (h : RegularValues f a b) (ν : ℝ) (p : ι → ℝ) : Prop where
  support_le : ∀ i, a i ≤ p i
  nu_le : ∀ i, ν ≤ p i
  below : ∀ i, ∀ t ∈ Ioo (a i) (b i), t < p i → h.virtual i t ≤ ν
  above : ∀ i, ∀ t ∈ Ioo (a i) (b i), p i < t → ν ≤ h.virtual i t

omit [Fintype ι] in
theorem measurableSet_noSale [Countable ι] (p : ι → ℝ) :
    MeasurableSet {v : ι → ℝ | ∀ i, v i < p i} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i) measurable_const

variable [LinearOrder ι]

/-- **Pointwise cutoff bound.** If the virtual price `ν ≥ 0` is posted by cutoffs `p` and no
value sits exactly at its cutoff, the copies auction of *any* prices `q` has virtual surplus at
most `∑ᵢ φᵢ(vᵢ) 1{vᵢ ≥ pᵢ} + ν 1{no item is affordable at p}`: its winner's virtual value is
either one of the nonnegative accepted terms or at most `ν` (CHK 2008, Corollaries 3 and 6 with
the virtual-surplus form of Lemma 9). -/
theorem copiesVirtualSurplus_le_of_cutoff (h : RegularValues f a b) {ν : ℝ} (hν : 0 ≤ ν)
    {p : ι → ℝ} (hc : IsVirtualCutoff h ν p) (q v : ι → ℝ)
    (hv : ∀ i, v i ∈ Ioo (a i) (b i)) (hvp : ∀ i, v i ≠ p i) :
    copiesVirtualSurplus h q v ≤
      ∑ i, {w | p i ≤ w i}.indicator (fun w => h.virtual i (w i)) v +
        {w | ∀ i, w i < p i}.indicator (fun _ => ν) v := by
  classical
  set S := ∑ i, {w | p i ≤ w i}.indicator (fun w => h.virtual i (w i)) v with hS
  have hacc : ∀ i, p i ≤ v i → ν ≤ h.virtual i (v i) := fun i hi =>
    hc.above i (v i) (hv i) (lt_of_le_of_ne hi (Ne.symm (hvp i)))
  have hterm : ∀ i, 0 ≤ {w | p i ≤ w i}.indicator (fun w => h.virtual i (w i)) v := by
    intro i
    rw [Set.indicator_apply]
    split_ifs with hi
    · exact hν.trans (hacc i hi)
    · exact le_rfl
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hterm i
  have hN0 : 0 ≤ {w | ∀ i, w i < p i}.indicator (fun _ => ν) v := by
    rw [Set.indicator_apply]; split_ifs <;> simp [hν]
  have hsingle : ∀ i, p i ≤ v i → h.virtual i (v i) ≤ S := by
    intro i hi
    have := Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
    rwa [Set.indicator_of_mem (show v ∈ {w | p i ≤ w i} from hi)] at this
  have hk : ∀ k, h.virtual k (v k) ≤ S + {w | ∀ i, w i < p i}.indicator (fun _ => ν) v := by
    intro k
    by_cases hk : p k ≤ v k
    · linarith [hsingle k hk]
    · have hlow : h.virtual k (v k) ≤ ν := hc.below k (v k) (hv k) (not_le.mp hk)
      by_cases hall : ∀ i, v i < p i
      · rw [Set.indicator_of_mem (show v ∈ {w | ∀ i, w i < p i} from hall)]
        linarith
      · push Not at hall
        obtain ⟨j, hj⟩ := hall
        linarith [hsingle j hj, hacc j hj]
  unfold copiesVirtualSurplus
  by_cases hex : ∃ k, StrictlyBest q v k
  · obtain ⟨k, hkb⟩ := hex
    rw [Finset.sum_eq_single k]
    · rw [Set.indicator_of_mem (show v ∈ {w | StrictlyBest q w k} from hkb)]
      exact hk k
    · intro j _ hjk
      rw [Set.indicator_of_notMem]
      exact fun hj => hjk (hj.unique hkb)
    · simp
  · push Not at hex
    rw [Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hex j) _]
    linarith

namespace RegularValues

variable (h : RegularValues f a b)
include h

/-- **Monopoly/cutoff bound.** For a virtual price `ν ≥ 0` posted by cutoffs `p` and *any* real
prices `q`, the copies auction of `q` has expected virtual surplus at most
`∑ᵢ pᵢ P(vᵢ ≥ pᵢ) + ν χ(p)`: integrate the pointwise bound and use
`E[φᵢ 1{vᵢ ≥ pᵢ}] = pᵢ P(vᵢ ≥ pᵢ)`, the expected revenue of posting `pᵢ` to copy `i` alone
(CHK 2008, Corollary 6 and Lemma 9). -/
theorem integral_copies_le_of_cutoff {ν : ℝ} (hν : 0 ≤ ν) {p : ι → ℝ}
    (hc : IsVirtualCutoff h ν p) (q : ι → ℝ) :
    ∫ v, copiesVirtualSurplus h q v ∂(Measure.pi (valueLaw f a b)) ≤
      ∑ i, p i * acceptProb f a b i (p i) + ν * noSaleProb f a b p := by
  classical
  have := h.isProbabilityMeasure
  set π := Measure.pi (valueLaw f a b)
  have hL : Integrable (copiesVirtualSurplus h q) π :=
    integrable_finsetSum _ fun i _ =>
      (h.integrable_virtual_eval i).indicator (measurableSet_strictlyBest q i)
  have hAi : ∀ i, Integrable ({w : ι → ℝ | p i ≤ w i}.indicator fun w => h.virtual i (w i)) π :=
    fun i => (h.integrable_virtual_eval i).indicator
      (measurableSet_le measurable_const (measurable_pi_apply i))
  have hN : Integrable ({w : ι → ℝ | ∀ i, w i < p i}.indicator fun _ => ν) π :=
    (integrable_const ν).indicator (measurableSet_noSale p)
  have hR : Integrable (fun v => ∑ i, {w | p i ≤ w i}.indicator (fun w => h.virtual i (w i)) v +
      {w | ∀ i, w i < p i}.indicator (fun _ => ν) v) π :=
    (integrable_finsetSum _ fun i _ => hAi i).add hN
  have hae : ∀ᵐ v ∂π, ∀ i, v i ∈ Ioo (a i) (b i) ∧ v i ≠ p i := by
    rw [ae_all_iff]
    intro i
    have hmp := measurePreserving_eval (valueLaw f a b) i
    rw [ae_iff]
    have hset : {v : ι → ℝ | ¬(v i ∈ Ioo (a i) (b i) ∧ v i ≠ p i)} =
        (fun v : ι → ℝ => v i) ⁻¹' ((Ioo (a i) (b i))ᶜ ∪ {p i}) := by
      ext v; simp only [mem_ofPred_eq, mem_preimage, mem_union, mem_compl_iff,
        mem_singleton_iff, ne_eq, not_and, not_not]; tauto
    rw [hset, hmp.measure_preimage (measurableSet_Ioo.compl.union
      (measurableSet_singleton _)).nullMeasurableSet]
    exact measure_union_null (ae_iff.mp (ae_valueLaw_mem_Ioo i)) (valueLaw_singleton i _)
  refine (integral_mono_ae hL hR ?_).trans_eq ?_
  · filter_upwards [hae] with v hv
    exact copiesVirtualSurplus_le_of_cutoff h hν hc q v (fun i => (hv i).1) (fun i => (hv i).2)
  · rw [integral_add (integrable_finsetSum _ fun i _ => hAi i) hN,
      integral_finsetSum _ fun i _ => hAi i, integral_indicator_const _ (measurableSet_noSale p),
      smul_eq_mul, measureReal_def]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hmp := measurePreserving_eval (valueLaw f a b) i
      have hG : Integrable ((Ici (p i)).indicator (h.virtual i)) (valueLaw f a b i) :=
        (h.integrable_virtual i).indicator measurableSet_Ici
      have hfun : ({w : ι → ℝ | p i ≤ w i}.indicator fun w => h.virtual i (w i)) =
          fun w => (Ici (p i)).indicator (h.virtual i) (w i) := by
        funext w; rfl
      rw [hfun, ← integral_map (measurable_pi_apply i).aemeasurable
        (by rw [hmp.map_eq]; exact hG.aestronglyMeasurable), hmp.map_eq,
        h.integral_indicator_Ici_virtual i (hc.support_le i)]
      rfl
    · unfold noSaleProb; ring

/-- **Lemma 8 of CHK 2008.** For nonnegative prices, `R_p ≥ χ(p) ∑ᵢ pᵢ P(vᵢ ≥ pᵢ)`: with
probability `P(vᵢ ≥ pᵢ) ∏ⱼ≠ᵢ P(vⱼ < pⱼ) ≥ P(vᵢ ≥ pᵢ) χ(p)` item `i` is the only affordable item,
and then the buyer takes it. -/
theorem noSaleProb_mul_sum_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    noSaleProb f a b p * ∑ i, p i * acceptProb f a b i (p i) ≤ expectedRevenue f a b p := by
  classical
  have := h.isProbabilityMeasure
  set π := Measure.pi (valueLaw f a b)
  set B : ι → Set (ι → ℝ) := fun i => Set.pi univ (update (fun j => Iio (p j)) i (Ici (p i)))
    with hB
  have hBmem : ∀ i v, v ∈ B i ↔ p i ≤ v i ∧ ∀ j, j ≠ i → v j < p j := by
    intro i v
    simp only [hB, mem_univ_pi]
    constructor
    · intro hv
      refine ⟨by simpa using hv i, fun j hj => ?_⟩
      have := hv j
      rwa [update_of_ne hj] at this
    · rintro ⟨hi, hj⟩ j
      by_cases hji : j = i
      · subst hji; simpa using hi
      · rw [update_of_ne hji]; exact hj j hji
  have hBmeas : ∀ i, MeasurableSet (B i) := fun i =>
    MeasurableSet.univ_pi fun j => by
      by_cases hji : j = i
      · subst hji; simp
      · rw [update_of_ne hji]; exact measurableSet_Iio
  have hpt : ∀ v, ∑ i, (B i).indicator (fun _ => p i) v ≤ revenue p v := by
    intro v
    by_cases hex : ∃ i, v ∈ B i
    · obtain ⟨i, hi⟩ := hex
      have hch : Chooses p v i := by
        rw [hBmem] at hi
        refine ⟨hi.1, fun j hj => Or.inl ?_⟩
        linarith [hi.2 j hj, hi.1]
      rw [revenue_eq_of_chooses hch, Finset.sum_eq_single i]
      · rw [Set.indicator_of_mem hi]
      · intro j _ hji
        rw [Set.indicator_of_notMem]
        intro hj
        rw [hBmem] at hi hj
        exact absurd hj.1 (not_le.mpr (hi.2 j hji))
      · simp
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (hex i) _]
      exact revenue_nonneg hp
  have hint : ∀ i, Integrable ((B i).indicator fun _ => p i) π := fun i =>
    (integrable_const (p i)).indicator (hBmeas i)
  have hrev : Integrable (revenue p) π :=
    integrable_finsetSum _ fun i _ =>
      (integrable_const (p i)).indicator (measurableSet_chooses p i)
  have hlow : ∑ i, p i * (π (B i)).toReal ≤ expectedRevenue f a b p := by
    have := integral_mono (integrable_finsetSum _ fun i _ => hint i) hrev hpt
    rw [integral_finsetSum _ fun i _ => hint i] at this
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ (hBmeas i), smul_eq_mul, measureReal_def, mul_comm]
  set F : ι → ℝ := fun j => (valueLaw f a b j (Iio (p j))).toReal with hF
  have hχ : noSaleProb f a b p = ∏ j, F j := by
    unfold noSaleProb
    have : {v : ι → ℝ | ∀ i, v i < p i} = Set.pi univ fun j => Iio (p j) := by
      ext v; simp
    rw [this, Measure.pi_pi, ENNReal.toReal_prod]
  have hBi : ∀ i, (π (B i)).toReal = acceptProb f a b i (p i) * ∏ j ∈ Finset.univ.erase i, F j := by
    intro i
    simp only [hB, π]
    rw [Measure.pi_pi, ENNReal.toReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  refine le_trans ?_ hlow
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hBi i, hχ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hFi : F i ≤ 1 := by
    simp only [hF]
    have := h.isProbabilityMeasure i
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hP : 0 ≤ ∏ j ∈ Finset.univ.erase i, F j :=
    Finset.prod_nonneg fun j _ => ENNReal.toReal_nonneg
  have hA : 0 ≤ p i * acceptProb f a b i (p i) := mul_nonneg (hp i) ENNReal.toReal_nonneg
  have hFi0 : 0 ≤ F i := ENNReal.toReal_nonneg
  calc F i * (∏ j ∈ Finset.univ.erase i, F j) * (p i * acceptProb f a b i (p i))
      ≤ 1 * (∏ j ∈ Finset.univ.erase i, F j) * (p i * acceptProb f a b i (p i)) := by
        gcongr
    _ = p i * (acceptProb f a b i (p i) * ∏ j ∈ Finset.univ.erase i, F j) := by ring

/-- **Lemma 7 of CHK 2008.** If every price is at least `ν`, then `R_p ≥ (1 - χ(p)) ν`: an item
is sold with probability `1 - χ(p)`, at a price at least `ν`. -/
theorem mul_one_sub_noSaleProb_le {ν : ℝ} {p : ι → ℝ} (hν : ∀ i, ν ≤ p i) :
    ν * (1 - noSaleProb f a b p) ≤ expectedRevenue f a b p := by
  classical
  have := h.isProbabilityMeasure
  set π := Measure.pi (valueLaw f a b)
  have hpt : ∀ v, ({w : ι → ℝ | ∀ i, w i < p i}ᶜ).indicator (fun _ => ν) v ≤ revenue p v := by
    intro v
    by_cases hv : v ∈ {w : ι → ℝ | ∀ i, w i < p i}
    · rw [Set.indicator_of_notMem (by simpa using hv), revenue_eq_zero_of_forall_lt hv]
    · rw [Set.indicator_of_mem (by simpa using hv)]
      have : ∃ j, p j ≤ v j := by simpa using hv
      obtain ⟨i, hi⟩ := exists_chooses this
      rw [revenue_eq_of_chooses hi]; exact hν i
  have hrev : Integrable (revenue p) π :=
    integrable_finsetSum _ fun i _ =>
      (integrable_const (p i)).indicator (measurableSet_chooses p i)
  have h1 := integral_mono ((integrable_const ν).indicator (measurableSet_noSale p).compl) hrev hpt
  rw [integral_indicator_const _ (measurableSet_noSale p).compl, smul_eq_mul,
    probReal_compl_eq_one_sub (measurableSet_noSale p)] at h1
  unfold expectedRevenue noSaleProb
  rw [← measureReal_def]
  linarith

/-- **Three-approximation from a virtual price with no-sale probability one half.** If the
virtual price `ν ≥ 0` is posted by cutoffs `p` with `χ(p) = 1/2`, then every real price vector
`q` earns at most three times the revenue of `p`. This is the conclusion of CHK 2008, Lemma 12
combined with Lemma 5, proved without Myerson's optimal auction `R_M`: the copies bound and the
cutoff bound replace the chain `R_q ≤ R_M ≤ R_{M_ν} + ν χ ≤ 3 R_p`. -/
theorem expectedRevenue_le_three_mul {ν : ℝ} (hν : 0 ≤ ν) {p : ι → ℝ}
    (hc : IsVirtualCutoff h ν p) (hχ : noSaleProb f a b p = 1 / 2) (q : ι → ℝ) :
    expectedRevenue f a b q ≤ 3 * expectedRevenue f a b p := by
  have h1 := h.expectedRevenue_le_copies q
  have h2 := h.integral_copies_le_of_cutoff hν hc q
  have h3 := h.noSaleProb_mul_sum_le (fun i => hν.trans (hc.nu_le i))
  have h4 := h.mul_one_sub_noSaleProb_le hc.nu_le
  rw [hχ] at h2 h3 h4
  linarith

/-- **Two-approximation at virtual price zero.** If the virtual price `0` is posted by cutoffs
`p` with `χ(p) ≥ 1/2`, then every real price vector `q` earns at most twice the revenue of `p`
(the conclusion of CHK 2008, Lemma 13 with Lemma 5, proved without `R_M`). -/
theorem expectedRevenue_le_two_mul {p : ι → ℝ} (hc : IsVirtualCutoff h 0 p)
    (hχ : 1 / 2 ≤ noSaleProb f a b p) (q : ι → ℝ) :
    expectedRevenue f a b q ≤ 2 * expectedRevenue f a b p := by
  have hp : ∀ i, 0 ≤ p i := hc.nu_le
  have h1 := h.expectedRevenue_le_copies q
  have h2 := h.integral_copies_le_of_cutoff le_rfl hc q
  have h3 := h.noSaleProb_mul_sum_le hp
  have hS : 0 ≤ ∑ i, p i * acceptProb f a b i (p i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) ENNReal.toReal_nonneg
  rw [zero_mul, add_zero] at h2
  nlinarith

end RegularValues

end Cutoff

/-! ### Reserve prices `rᵢ(ν)` and Theorem 14 -/

section Theorem14

variable {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {a b : ι → ℝ}

namespace RegularValues

open Classical in
/-- **Reserve price** `rᵢ(ν) = φᵢ⁻¹(ν)` (CHK 2008, §2), with explicit inverse conventions: the
infimum of the interior points of the support whose virtual valuation is at least `ν` (at a jump
of `φᵢ` the infimum itself need not qualify; it is `aᵢ` when every interior point qualifies and
the left end of a flat piece of `φᵢ` at level `ν`). When no interior point qualifies, the price
is `max ν bᵢ`, at which sale has probability zero. -/
noncomputable def reservePrice (h : RegularValues f a b) (i : ι) (ν : ℝ) : ℝ :=
  if ∃ t ∈ Ioo (a i) (b i), ν ≤ h.virtual i t then
    sInf {t | t ∈ Ioo (a i) (b i) ∧ ν ≤ h.virtual i t}
  else max ν (b i)

variable (h : RegularValues f a b)
include h

omit [Fintype ι] in
/-- **Fact 4 of CHK 2008.** `φᵢ(t) ≤ t` on the interior of the support. -/
theorem virtual_le_self (i : ι) {t : ℝ} (ht : t ∈ Ioo (a i) (b i)) : h.virtual i t ≤ t := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable i le_rfl ht.1.le ht.2.le) (h.intervalIntegrable i ht.1.le ht.2.le le_rfl)
  have hnn : 0 ≤ ∫ s in t..b i, f i s :=
    (intervalIntegral.intervalIntegral_pos_of_pos_on (h.intervalIntegrable i ht.1.le ht.2.le le_rfl)
      (fun u hu => h.pos i u ⟨ht.1.trans hu.1, hu.2⟩) ht.2).le
  rw [h.one i] at hsplit
  have hq : 0 ≤ (1 - ∫ s in a i..t, f i s) / f i t :=
    div_nonneg (by linarith) (h.pos i t ht).le
  change t - (1 - ∫ s in a i..t, f i s) / f i t ≤ t
  linarith

omit [Fintype ι] in
theorem reservePrice_of_exists (i : ι) {ν : ℝ}
    (hS : ∃ t ∈ Ioo (a i) (b i), ν ≤ h.virtual i t) :
    h.reservePrice i ν = sInf {t | t ∈ Ioo (a i) (b i) ∧ ν ≤ h.virtual i t} := by
  simp only [reservePrice, hS, ↓reduceIte]

omit [Fintype ι] in
theorem reservePrice_of_not_exists (i : ι) {ν : ℝ}
    (hS : ¬ ∃ t ∈ Ioo (a i) (b i), ν ≤ h.virtual i t) : h.reservePrice i ν = max ν (b i) := by
  simp only [reservePrice, hS, ↓reduceIte]

omit [Fintype ι] in
theorem reservePrice_le_of_mem (i : ι) {ν t : ℝ} (ht : t ∈ Ioo (a i) (b i))
    (hφ : ν ≤ h.virtual i t) : h.reservePrice i ν ≤ t := by
  rw [h.reservePrice_of_exists i ⟨t, ht, hφ⟩]
  exact csInf_le ⟨a i, fun s hs => hs.1.1.le⟩ ⟨ht, hφ⟩

omit [Fintype ι] in
/-- A lower bound (at most `bᵢ`) for every interior point of virtual value at least `ν` bounds
`rᵢ(ν)`. -/
theorem le_reservePrice_of_forall (i : ι) {ν c : ℝ}
    (hc : ∀ t ∈ Ioo (a i) (b i), ν ≤ h.virtual i t → c ≤ t) (hcb : c ≤ b i) :
    c ≤ h.reservePrice i ν := by
  by_cases hS : ∃ t ∈ Ioo (a i) (b i), ν ≤ h.virtual i t
  · rw [h.reservePrice_of_exists i hS]
    obtain ⟨t, ht, hφ⟩ := hS
    exact le_csInf ⟨t, ht, hφ⟩ fun s hs => hc s hs.1 hs.2
  · rw [h.reservePrice_of_not_exists i hS]
    exact hcb.trans (le_max_right _ _)

omit [Fintype ι] in
theorem left_le_reservePrice (i : ι) (ν : ℝ) : a i ≤ h.reservePrice i ν :=
  h.le_reservePrice_of_forall i (fun _ ht _ => ht.1.le) (h.lt i).le

omit [Fintype ι] in
theorem nu_le_reservePrice (i : ι) (ν : ℝ) : ν ≤ h.reservePrice i ν := by
  by_cases hS : ∃ t ∈ Ioo (a i) (b i), ν ≤ h.virtual i t
  · rw [h.reservePrice_of_exists i hS]
    obtain ⟨t, ht, hφ⟩ := hS
    exact le_csInf ⟨t, ht, hφ⟩ fun s hs => hs.2.trans (h.virtual_le_self i hs.1)
  · rw [h.reservePrice_of_not_exists i hS]
    exact le_max_left _ _

omit [Fintype ι] in
/-- Above `rᵢ(ν)` on the interior the virtual valuation is at least `ν` (also at a jump of
`φᵢ`, where `rᵢ(ν)` itself may have virtual value below `ν`). -/
theorem le_virtual_of_reservePrice_lt (i : ι) {ν t : ℝ} (ht : t ∈ Ioo (a i) (b i))
    (hrt : h.reservePrice i ν < t) : ν ≤ h.virtual i t := by
  by_cases hS : ∃ t ∈ Ioo (a i) (b i), ν ≤ h.virtual i t
  · rw [h.reservePrice_of_exists i hS] at hrt
    obtain ⟨u, hu, hφu⟩ := hS
    have hne : ({t | t ∈ Ioo (a i) (b i) ∧ ν ≤ h.virtual i t}).Nonempty := ⟨u, hu, hφu⟩
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne hrt
    exact hs.2.trans (h.regular i hs.1 ht hst.le)
  · rw [h.reservePrice_of_not_exists i hS] at hrt
    exact absurd (ht.2.trans_le (le_max_right _ _)) (not_lt.mpr hrt.le)

omit [Fintype ι] in
theorem virtual_le_of_lt_reservePrice (i : ι) {ν t : ℝ} (ht : t ∈ Ioo (a i) (b i))
    (htr : t < h.reservePrice i ν) : h.virtual i t ≤ ν := by
  by_contra hlt
  exact absurd (h.reservePrice_le_of_mem i ht (not_le.mp hlt).le) (not_le.mpr htr)

omit [Fintype ι] in
/-- If every interior point has virtual value at least `ν`, then `rᵢ(ν) = aᵢ`. -/
theorem reservePrice_eq_left (i : ι) {ν : ℝ} (hall : ∀ t ∈ Ioo (a i) (b i), ν ≤ h.virtual i t) :
    h.reservePrice i ν = a i := by
  have hm : (a i + b i) / 2 ∈ Ioo (a i) (b i) := ⟨by linarith [h.lt i], by linarith [h.lt i]⟩
  rw [h.reservePrice_of_exists i ⟨_, hm, hall _ hm⟩]
  have hset : {t | t ∈ Ioo (a i) (b i) ∧ ν ≤ h.virtual i t} = Ioo (a i) (b i) := by
    ext t; exact ⟨fun ht => ht.1, fun ht => ⟨ht, hall t ht⟩⟩
  rw [hset, csInf_Ioo (h.lt i)]

omit [Fintype ι] in
/-- If no interior point reaches virtual value `ν`, then `rᵢ(ν) = max ν bᵢ` (no sale). -/
theorem reservePrice_eq_max (i : ι) {ν : ℝ} (hnone : ∀ t ∈ Ioo (a i) (b i), h.virtual i t < ν) :
    h.reservePrice i ν = max ν (b i) :=
  h.reservePrice_of_not_exists i fun ⟨t, ht, hφ⟩ => absurd hφ (not_le.mpr (hnone t ht))

omit [Fintype ι] in
theorem reservePrice_le_max (i : ι) (ν : ℝ) : h.reservePrice i ν ≤ max ν (b i) := by
  by_cases hS : ∃ t ∈ Ioo (a i) (b i), ν ≤ h.virtual i t
  · obtain ⟨t, ht, hφ⟩ := hS
    exact (h.reservePrice_le_of_mem i ht hφ).trans (ht.2.le.trans (le_max_right _ _))
  · rw [h.reservePrice_of_not_exists i hS]

omit [Fintype ι] in
/-- The reserve prices `r(ν)` post the virtual price `ν`. -/
theorem isVirtualCutoff_reservePrice (ν : ℝ) :
    IsVirtualCutoff h ν (fun i => h.reservePrice i ν) :=
  ⟨fun i => h.left_le_reservePrice i ν, fun i => h.nu_le_reservePrice i ν,
    fun i _ ht htr => h.virtual_le_of_lt_reservePrice i ht htr,
    fun i _ ht htr => h.le_virtual_of_reservePrice_lt i ht htr⟩

omit [Fintype ι] in
/-- Reserve prices increase with the virtual price. -/
theorem reservePrice_mono (i : ι) : Monotone (h.reservePrice i) := by
  intro ν ν' hνν'
  by_cases hS' : ∃ t ∈ Ioo (a i) (b i), ν' ≤ h.virtual i t
  · obtain ⟨t₀, ht₀, hφ₀⟩ := hS'
    refine h.le_reservePrice_of_forall i
      (fun t ht hφ => h.reservePrice_le_of_mem i ht (hνν'.trans hφ)) ?_
    exact (h.reservePrice_le_of_mem i ht₀ (hνν'.trans hφ₀)).trans ht₀.2.le
  · rw [h.reservePrice_of_not_exists i hS']
    exact (h.reservePrice_le_max i ν).trans (max_le_max hνν' le_rfl)

/-- The no-sale probability increases with the prices. -/
theorem noSaleProb_mono {p p' : ι → ℝ} (hpp' : ∀ i, p i ≤ p' i) :
    noSaleProb f a b p ≤ noSaleProb f a b p' := by
  have := h.isProbabilityMeasure
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun v hv i => (hv i).trans_le (hpp' i))

omit h in
theorem expectedRevenue_nonneg [LinearOrder ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    0 ≤ expectedRevenue f a b p :=
  integral_nonneg fun _ => revenue_nonneg hp

variable [LinearOrder ι]

/-- **Theorem 14 of CHK 2008** (arXiv:0808.1671v1, §3.1). Let the unit-demand buyer's item
values be independent and regular in the sense of `RegularValues`, and let `ν₁/₂` be a virtual
price whose reserve prices leave every item unsold with probability one half,
`χ(r(ν₁/₂)) = 1/2` (such `ν₁/₂` need not exist; see `exists_cutoff_noSaleProb_eq_half`). With
`ν = max(0, ν₁/₂)`, the pricing `p = r(ν)` earns at least a third of the expected revenue of every
real item-price vector `q`, the buyer choosing as in `Chooses` under both. -/
theorem expectedRevenue_le_three_mul_reservePrice (ν₁₂ : ℝ)
    (hν₁₂ : noSaleProb f a b (fun i => h.reservePrice i ν₁₂) = 1 / 2) (q : ι → ℝ) :
    expectedRevenue f a b q ≤
      3 * expectedRevenue f a b (fun i => h.reservePrice i (max 0 ν₁₂)) := by
  by_cases h0 : 0 ≤ ν₁₂
  · rw [max_eq_right h0]
    exact h.expectedRevenue_le_three_mul h0 (h.isVirtualCutoff_reservePrice ν₁₂) hν₁₂ q
  · have hlt : ν₁₂ ≤ 0 := (not_le.mp h0).le
    rw [max_eq_left hlt]
    have hc := h.isVirtualCutoff_reservePrice 0
    have hχ : 1 / 2 ≤ noSaleProb f a b (fun i => h.reservePrice i 0) := by
      rw [← hν₁₂]; exact h.noSaleProb_mono fun i => h.reservePrice_mono i hlt
    have h2 := h.expectedRevenue_le_two_mul hc hχ q
    have hR := expectedRevenue_nonneg (f := f) (a := a) (b := b) hc.nu_le
    linarith

end RegularValues

end Theorem14

/-! ### Existence of the virtual price `ν₁/₂` and of a single virtual price -/

section Existence

variable {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {a b : ι → ℝ}

namespace RegularValues

variable (h : RegularValues f a b)
include h

omit [Fintype ι] in
/-- The distribution function `P(vᵢ < t)` is `Fᵢ` of `t` clamped to the support. -/
theorem valueLaw_Iio_toReal (i : ι) (t : ℝ) :
    (valueLaw f a b i (Iio t)).toReal = ∫ s in a i..(projIcc (a i) (b i) (h.lt i).le t), f i s := by
  have := h.isProbabilityMeasure i
  have hc : (valueLaw f a b i (Iio t)).toReal = 1 - (valueLaw f a b i (Ioi t)).toReal := by
    rw [← measureReal_def, ← measureReal_def, ← compl_Ici,
      probReal_compl_eq_one_sub measurableSet_Ici, measureReal_def, measureReal_def,
      valueLaw_Ici_eq_Ioi]
  rcases lt_or_ge t (a i) with hta | hta
  · rw [projIcc_of_le_left _ hta.le, intervalIntegral.integral_same, hc,
      h.valueLaw_Ioi_of_lt i hta, ENNReal.toReal_one, sub_self]
  rcases le_or_gt t (b i) with htb | htb
  · rw [projIcc_of_mem _ ⟨hta, htb⟩, hc, h.valueLaw_Ioi_toReal i ⟨hta, htb⟩]
    ring
  · rw [projIcc_of_right_le _ htb.le, h.one i, hc, valueLaw_Ioi_of_le i htb.le,
      ENNReal.toReal_zero, sub_zero]

omit [Fintype ι] in
/-- Value laws have continuous distribution functions. -/
theorem continuous_valueLaw_Iio (i : ι) :
    Continuous fun t => (valueLaw f a b i (Iio t)).toReal := by
  have hF := h.continuousOn_cdf i
  simp_rw [h.valueLaw_Iio_toReal i]
  exact hF.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun t => (projIcc (a i) (b i) (h.lt i).le t).2

/-- `χ(p) = ∏ᵢ P(vᵢ < pᵢ)`, by independence. -/
theorem noSaleProb_eq_prod (p : ι → ℝ) :
    noSaleProb f a b p = ∏ i, (valueLaw f a b i (Iio (p i))).toReal := by
  have := h.isProbabilityMeasure
  unfold noSaleProb
  have : {v : ι → ℝ | ∀ i, v i < p i} = Set.pi univ fun j => Iio (p j) := by
    ext v; simp
  rw [this, Measure.pi_pi, ENNReal.toReal_prod]

theorem continuous_noSaleProb_comp {α : Type*} [TopologicalSpace α] {g : α → ι → ℝ}
    (hg : ∀ i, Continuous fun s => g s i) :
    Continuous fun s => noSaleProb f a b (g s) := by
  simp_rw [h.noSaleProb_eq_prod]
  exact continuous_finsetProd _ fun i _ => (h.continuous_valueLaw_Iio i).comp (hg i)

omit [Fintype ι] in
/-- Prices squeezed between two cutoff vectors of the same virtual price are cutoffs too. -/
theorem IsVirtualCutoff.of_le_of_le {ν : ℝ} {p₁ p₂ p : ι → ℝ} (h₁ : IsVirtualCutoff h ν p₁)
    (h₂ : IsVirtualCutoff h ν p₂) (hp₁ : ∀ i, p₁ i ≤ p i) (hp₂ : ∀ i, p i ≤ p₂ i) :
    IsVirtualCutoff h ν p :=
  ⟨fun i => (h₁.support_le i).trans (hp₁ i), fun i => (h₁.nu_le i).trans (hp₁ i),
    fun i t ht htp => h₂.below i t ht (htp.trans_le (hp₂ i)),
    fun i t ht htp => h₁.above i t ht ((hp₁ i).trans_lt htp)⟩

/-- **The critical virtual price.** For a nonempty set of items there is a virtual price `ν⋆`
with two cutoff vectors `p⁻ ≤ r(ν⋆) ≤ p⁺` posting it such that `χ(p⁻) ≤ 1/2 ≤ χ(p⁺)` and
`χ(r(ν)) > 1/2` for every `ν > ν⋆`. (In the proof `ν⋆ = sup {ν | χ(r(ν)) ≤ 1/2}` and `p⁻`, `p⁺`
are the left and right limits of `r` at `ν⋆`.) This handles flat pieces of the virtual
valuations, where `ν ↦ χ(r(ν))` jumps. -/
theorem exists_critical [Nonempty ι] :
    ∃ ν₀ : ℝ, ∃ pl pr : ι → ℝ, IsVirtualCutoff h ν₀ pl ∧ IsVirtualCutoff h ν₀ pr ∧
      (∀ i, pl i ≤ h.reservePrice i ν₀) ∧ (∀ i, h.reservePrice i ν₀ ≤ pr i) ∧
      noSaleProb f a b pl ≤ 1 / 2 ∧ 1 / 2 ≤ noSaleProb f a b pr ∧
      (∀ ν, ν₀ < ν → 1 / 2 < noSaleProb f a b (fun i => h.reservePrice i ν)) := by
  classical
  set χr : ℝ → ℝ := fun ν => noSaleProb f a b (fun i => h.reservePrice i ν) with hχr
  have hmono : Monotone χr := fun ν ν' hνν' =>
    h.noSaleProb_mono fun i => h.reservePrice_mono i hνν'
  set A := {ν : ℝ | χr ν ≤ 1 / 2}
  -- a virtual price whose reserve price for one item leaves it unsold w.p. below 1/2
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hG0 : (valueLaw f a b i₀ (Iio (a i₀))).toReal = 0 := by
    rw [h.valueLaw_Iio_toReal i₀, projIcc_left, intervalIntegral.integral_same]
  have hev : ∀ᶠ t in nhdsWithin (a i₀) (Ioi (a i₀)),
      (valueLaw f a b i₀ (Iio t)).toReal < 1 / 2 ∧ t ∈ Ioo (a i₀) (b i₀) := by
    refine Filter.Eventually.and ?_ (Ioo_mem_nhdsGT (h.lt i₀))
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    exact ((h.continuous_valueLaw_Iio i₀).continuousAt (x := a i₀)).eventually
      (gt_mem_nhds (by simp only [hG0]; norm_num))
  obtain ⟨t₀, ht₀, ht₀I⟩ := hev.exists
  set ν₁ := h.virtual i₀ t₀
  have hA : ν₁ ∈ A := by
    change χr ν₁ ≤ 1 / 2
    rw [hχr]
    simp only
    rw [h.noSaleProb_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hle1 : ∏ j ∈ Finset.univ.erase i₀,
        (valueLaw f a b j (Iio (h.reservePrice j ν₁))).toReal ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => ENNReal.toReal_nonneg) (fun j _ => by
        have := h.isProbabilityMeasure j
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    have hP0 : 0 ≤ ∏ j ∈ Finset.univ.erase i₀,
        (valueLaw f a b j (Iio (h.reservePrice j ν₁))).toReal :=
      Finset.prod_nonneg fun j _ => ENNReal.toReal_nonneg
    have hr : (valueLaw f a b i₀ (Iio (h.reservePrice i₀ ν₁))).toReal ≤
        (valueLaw f a b i₀ (Iio t₀)).toReal := by
      have := h.isProbabilityMeasure i₀
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Iio_subset_Iio (h.reservePrice_le_of_mem i₀ ht₀I le_rfl)))
    have h0 : 0 ≤ (valueLaw f a b i₀ (Iio (h.reservePrice i₀ ν₁))).toReal :=
      ENNReal.toReal_nonneg
    nlinarith
  -- above every top of support nothing sells
  set M := ∑ i, |b i|
  have hM : ∀ i, b i ≤ M := fun i => (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i))
  have hAbdd : BddAbove A := by
    refine ⟨M, fun ν hν => ?_⟩
    by_contra hlt
    push Not at hlt
    have hone : χr ν = 1 := by
      rw [hχr]
      simp only
      rw [h.noSaleProb_eq_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      have hr : h.reservePrice i ν = max ν (b i) := h.reservePrice_eq_max i fun t ht =>
        lt_of_le_of_lt (h.virtual_le_self i ht) (ht.2.trans ((hM i).trans_lt hlt))
      rw [hr, h.valueLaw_Iio_toReal i, projIcc_of_right_le _ (le_max_right _ _), h.one i]
    have : χr ν ≤ 1 / 2 := hν
    linarith
  set ν₀ := sSup A
  have hbelow : ∀ ν, ν < ν₀ → χr ν ≤ 1 / 2 := by
    intro ν hν
    obtain ⟨ν', hν'A, hνν'⟩ := exists_lt_of_lt_csSup ⟨ν₁, hA⟩ hν
    exact (hmono hνν'.le).trans hν'A
  have habove : ∀ ν, ν₀ < ν → 1 / 2 < χr ν := by
    intro ν hν
    by_contra hle
    push Not at hle
    exact absurd (le_csSup hAbdd hle) (not_le.mpr hν)
  set pl : ι → ℝ := fun i => sSup (h.reservePrice i '' Iio ν₀)
  set pr : ι → ℝ := fun i => sInf (h.reservePrice i '' Ioi ν₀)
  have hbddl : ∀ i, BddAbove (h.reservePrice i '' Iio ν₀) := fun i =>
    ⟨h.reservePrice i ν₀, by
      rintro _ ⟨ν, hν, rfl⟩; exact h.reservePrice_mono i (le_of_lt hν)⟩
  have hbddr : ∀ i, BddBelow (h.reservePrice i '' Ioi ν₀) := fun i =>
    ⟨h.reservePrice i ν₀, by
      rintro _ ⟨ν, hν, rfl⟩; exact h.reservePrice_mono i (le_of_lt hν)⟩
  have hnel : ∀ i, (h.reservePrice i '' Iio ν₀).Nonempty := fun i =>
    ⟨_, ν₀ - 1, by simp, rfl⟩
  have hner : ∀ i, (h.reservePrice i '' Ioi ν₀).Nonempty := fun i =>
    ⟨_, ν₀ + 1, by simp, rfl⟩
  have hplr : ∀ i, pl i ≤ h.reservePrice i ν₀ := fun i =>
    csSup_le (hnel i) (by rintro _ ⟨ν, hν, rfl⟩; exact h.reservePrice_mono i (le_of_lt hν))
  have hrpr : ∀ i, h.reservePrice i ν₀ ≤ pr i := fun i =>
    le_csInf (hner i) (by rintro _ ⟨ν, hν, rfl⟩; exact h.reservePrice_mono i (le_of_lt hν))
  have hcut : ∀ ν, IsVirtualCutoff h ν (fun i => h.reservePrice i ν) :=
    h.isVirtualCutoff_reservePrice
  have hcl : IsVirtualCutoff h ν₀ pl := by
    refine ⟨fun i => ?_, fun i => ?_, fun i t ht htp => ?_, fun i t ht htp => ?_⟩
    · exact ((hcut (ν₀ - 1)).support_le i).trans (le_csSup (hbddl i) ⟨ν₀ - 1, by simp, rfl⟩)
    · refine le_of_forall_lt_imp_le_of_dense fun ν hν => ?_
      exact ((hcut ν).nu_le i).trans (le_csSup (hbddl i) ⟨ν, hν, rfl⟩)
    · obtain ⟨_, ⟨ν, hν, rfl⟩, htν⟩ := exists_lt_of_lt_csSup (hnel i) htp
      exact ((hcut ν).below i t ht htν).trans (le_of_lt hν)
    · refine le_of_forall_lt_imp_le_of_dense fun ν hν => ?_
      exact (hcut ν).above i t ht ((le_csSup (hbddl i) ⟨ν, hν, rfl⟩).trans_lt htp)
  have hcr : IsVirtualCutoff h ν₀ pr := by
    refine ⟨fun i => ?_, fun i => ?_, fun i t ht htp => ?_, fun i t ht htp => ?_⟩
    · exact le_csInf (hner i) (by rintro _ ⟨ν, _, rfl⟩; exact (hcut ν).support_le i)
    · exact le_csInf (hner i)
        (by rintro _ ⟨ν, hν, rfl⟩; exact (le_of_lt hν).trans ((hcut ν).nu_le i))
    · refine le_of_forall_gt_imp_ge_of_dense fun ν hν => ?_
      exact (hcut ν).below i t ht (htp.trans_le (csInf_le (hbddr i) ⟨ν, hν, rfl⟩))
    · obtain ⟨_, ⟨ν, hν, rfl⟩, hνt⟩ := exists_lt_of_csInf_lt (hner i) htp
      exact (le_of_lt hν).trans ((hcut ν).above i t ht hνt)
  -- limits of `χ ∘ r` from the left and from the right
  have hcont : Continuous fun p : ι → ℝ => noSaleProb f a b p :=
    h.continuous_noSaleProb_comp (g := fun p => p) fun i => continuous_apply i
  have htl : Filter.Tendsto χr (nhdsWithin ν₀ (Iio ν₀)) (nhds (noSaleProb f a b pl)) := by
    have hp : Filter.Tendsto (fun ν => fun i => h.reservePrice i ν) (nhdsWithin ν₀ (Iio ν₀))
        (nhds pl) := tendsto_pi_nhds.mpr fun i => (h.reservePrice_mono i).tendsto_nhdsLT ν₀
    exact (hcont.tendsto pl).comp hp
  have htr : Filter.Tendsto χr (nhdsWithin ν₀ (Ioi ν₀)) (nhds (noSaleProb f a b pr)) := by
    have hp : Filter.Tendsto (fun ν => fun i => h.reservePrice i ν) (nhdsWithin ν₀ (Ioi ν₀))
        (nhds pr) := tendsto_pi_nhds.mpr fun i => (h.reservePrice_mono i).tendsto_nhdsGT ν₀
    exact (hcont.tendsto pr).comp hp
  have hl : noSaleProb f a b pl ≤ 1 / 2 :=
    le_of_tendsto htl (eventually_nhdsWithin_of_forall fun ν hν => hbelow ν hν)
  have hr : 1 / 2 ≤ noSaleProb f a b pr :=
    ge_of_tendsto htr (eventually_nhdsWithin_of_forall fun ν hν => (habove ν hν).le)
  exact ⟨ν₀, pl, pr, hcl, hcr, hplr, hrpr, hl, hr, habove⟩

variable [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
/-- Cutoffs of a higher virtual price sell each item with no greater probability: if `p` posts
`ν` and `p'` posts `ν' > ν`, then `P(vᵢ < pᵢ) ≤ P(vᵢ < p'ᵢ)` for every item. -/
theorem valueLaw_Iio_le_of_cutoff {ν ν' : ℝ} {p p' : ι → ℝ} (hc : IsVirtualCutoff h ν p)
    (hc' : IsVirtualCutoff h ν' p') (hνν' : ν < ν') (i : ι) :
    (valueLaw f a b i (Iio (p i))).toReal ≤ (valueLaw f a b i (Iio (p' i))).toReal := by
  have := h.isProbabilityMeasure i
  rcases le_or_gt (p i) (p' i) with hle | hlt
  · exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iio_subset_Iio hle))
  · by_cases hb : p' i < b i
    · exfalso
      set m := min (p i) (b i)
      have hm : p' i < m := lt_min hlt hb
      have ha := hc'.support_le i
      have htI : (p' i + m) / 2 ∈ Ioo (a i) (b i) :=
        ⟨by linarith, by linarith [min_le_right (p i) (b i)]⟩
      have h₁ := hc'.above i _ htI (by linarith)
      have h₂ := hc.below i _ htI (by linarith [min_le_left (p i) (b i)])
      linarith
    · push Not at hb
      rw [h.valueLaw_Iio_toReal i (p' i), projIcc_of_right_le _ hb, h.one i]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

omit [LinearOrder ι] in
theorem noSaleProb_le_of_cutoff {ν ν' : ℝ} {p p' : ι → ℝ} (hc : IsVirtualCutoff h ν p)
    (hc' : IsVirtualCutoff h ν' p') (hνν' : ν < ν') :
    noSaleProb f a b p ≤ noSaleProb f a b p' := by
  rw [h.noSaleProb_eq_prod, h.noSaleProb_eq_prod]
  exact Finset.prod_le_prod₀ (fun i _ => ENNReal.toReal_nonneg)
    (fun i _ => h.valueLaw_Iio_le_of_cutoff hc hc' hνν' i)

omit [LinearOrder ι] in
/-- **The generalized `ν₁/₂` always exists.** For a nonempty set of items with regular values
there is a virtual price `ν₁/₂` and a vector `p` of cutoff prices posting it with `χ(p) = 1/2`.
Off flat pieces of the virtual valuations `p = r(ν₁/₂)`; on a flat piece `p` lies between the
left and right limits of `r` (a generalized inverse of `φ`). -/
theorem exists_cutoff_noSaleProb_eq_half [Nonempty ι] :
    ∃ ν₁₂ : ℝ, ∃ p : ι → ℝ, IsVirtualCutoff h ν₁₂ p ∧ noSaleProb f a b p = 1 / 2 := by
  obtain ⟨ν₀, pl, pr, hcl, hcr, hplr, hrpr, hl, hr, -⟩ := h.exists_critical
  have hle : ∀ i, pl i ≤ pr i := fun i => (hplr i).trans (hrpr i)
  set g : ℝ → ι → ℝ := fun s i => pl i + s * (pr i - pl i)
  have hgc : Continuous fun s => noSaleProb f a b (g s) :=
    h.continuous_noSaleProb_comp fun i => by fun_prop
  have hg0 : g 0 = pl := by funext i; simp [g]
  have hg1 : g 1 = pr := by funext i; simp [g]
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hgc.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc (noSaleProb f a b (g 0)) (noSaleProb f a b (g 1)) by
      rw [hg0, hg1]; exact ⟨hl, hr⟩)
  refine ⟨ν₀, g s, IsVirtualCutoff.of_le_of_le h hcl hcr
    (fun i => le_add_of_nonneg_right (mul_nonneg hs.1 (sub_nonneg.mpr (hle i))))
    (fun i => ?_), hgs⟩
  have : s * (pr i - pl i) ≤ 1 * (pr i - pl i) :=
    mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr (hle i))
  simp only [g]; linarith

/-- **Theorem 14 of CHK 2008 with a generalized inverse.** If cutoff prices `p` post the
virtual price `ν₁/₂` with `χ(p) = 1/2`, the clamped rule (`p` when `ν₁/₂ ≥ 0`, else `r(0)`)
earns at least a third of the revenue of every real price vector. With `p = r(ν₁/₂)` this is
`expectedRevenue_le_three_mul_reservePrice`; `exists_cutoff_noSaleProb_eq_half` supplies such
`ν₁/₂` and `p` for every nonempty finite market with regular item values. -/
theorem expectedRevenue_le_three_mul_of_cutoff_half {ν₁₂ : ℝ} {p : ι → ℝ}
    (hc : IsVirtualCutoff h ν₁₂ p) (hχ : noSaleProb f a b p = 1 / 2) (q : ι → ℝ) :
    expectedRevenue f a b q ≤
      3 * expectedRevenue f a b (if 0 ≤ ν₁₂ then p else fun i => h.reservePrice i 0) := by
  by_cases h0 : 0 ≤ ν₁₂
  · simp only [h0, ↓reduceIte]
    exact h.expectedRevenue_le_three_mul h0 hc hχ q
  · simp only [h0, ↓reduceIte]
    have hc0 := h.isVirtualCutoff_reservePrice 0
    have hχ0 : 1 / 2 ≤ noSaleProb f a b (fun i => h.reservePrice i 0) :=
      hχ ▸ h.noSaleProb_le_of_cutoff hc hc0 (not_le.mp h0)
    have h2 := h.expectedRevenue_le_two_mul hc0 hχ0 q
    have hR := expectedRevenue_nonneg (f := f) (a := a) (b := b) hc0.nu_le
    linarith

/-- **A single virtual price is a 3-approximation for every regular instance.** An extension of
CHK 2008, §3.1, beyond the paper's `r(ν)` (whose `ν₁/₂` can fail to exist at a flat piece of
some `φᵢ`): some prices `p` posting a single virtual price `ν ≥ 0` earn at least a third of the
revenue of every real price vector. -/
theorem exists_isVirtualCutoff_three_mul :
    ∃ ν : ℝ, 0 ≤ ν ∧ ∃ p : ι → ℝ, IsVirtualCutoff h ν p ∧
      ∀ q, expectedRevenue f a b q ≤ 3 * expectedRevenue f a b p := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, le_rfl, _, h.isVirtualCutoff_reservePrice 0, fun q => ?_⟩
    simp [expectedRevenue, revenue]
  obtain ⟨ν₁₂, p, hc, hχ⟩ := h.exists_cutoff_noSaleProb_eq_half
  by_cases h0 : 0 ≤ ν₁₂
  · refine ⟨ν₁₂, h0, p, hc, fun q => ?_⟩
    simpa [h0] using h.expectedRevenue_le_three_mul_of_cutoff_half hc hχ q
  · refine ⟨0, le_rfl, _, h.isVirtualCutoff_reservePrice 0, fun q => ?_⟩
    simpa [h0] using h.expectedRevenue_le_three_mul_of_cutoff_half hc hχ q

omit [LinearOrder ι] in
/-- **Existence of `ν₁/₂` for strictly regular values.** In a nonempty finite market, if each
virtual valuation is strictly increasing on its support interior, some virtual price `ν₁/₂`
has `χ(r(ν₁/₂)) = 1/2`, so Theorem 14 applies as stated. For merely regular values `χ(r(ν))`
can jump over `1/2` at a flat piece; `exists_isVirtualCutoff_three_mul` covers that case. -/
theorem exists_noSaleProb_reservePrice_eq_half [Nonempty ι]
    (hstrict : ∀ i, StrictMonoOn (h.virtual i) (Ioo (a i) (b i))) :
    ∃ ν₁₂ : ℝ, noSaleProb f a b (fun i => h.reservePrice i ν₁₂) = 1 / 2 := by
  obtain ⟨ν₀, pl, pr, hcl, hcr, hplr, hrpr, hl, hr, -⟩ := h.exists_critical
  -- under strict regularity the left and right cutoffs have the same distribution values
  have heq : ∀ i, (valueLaw f a b i (Iio (pl i))).toReal =
      (valueLaw f a b i (Iio (pr i))).toReal := by
    intro i
    have hle : pl i ≤ pr i := (hplr i).trans (hrpr i)
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq]
    · by_cases hb : pl i < b i
      · exfalso
        set m := min (pr i) (b i)
        have hm : pl i < m := lt_min hlt hb
        have ha := hcl.support_le i
        have ht₁ : (2 * pl i + m) / 3 ∈ Ioo (a i) (b i) :=
          ⟨by linarith, by linarith [min_le_right (pr i) (b i)]⟩
        have ht₂ : (pl i + 2 * m) / 3 ∈ Ioo (a i) (b i) :=
          ⟨by linarith, by linarith [min_le_right (pr i) (b i)]⟩
        have h₁ := hcl.above i _ ht₁ (by linarith)
        have h₂ := hcr.below i _ ht₂ (by linarith [min_le_left (pr i) (b i)])
        have h₁₂ := hstrict i ht₁ ht₂ (by linarith)
        linarith
      · push Not at hb
        rw [h.valueLaw_Iio_toReal i, h.valueLaw_Iio_toReal i, projIcc_of_right_le _ hb,
          projIcc_of_right_le _ (hb.trans hle)]
  have hlr : noSaleProb f a b pl = noSaleProb f a b pr := by
    rw [h.noSaleProb_eq_prod, h.noSaleProb_eq_prod]
    exact Finset.prod_congr rfl fun i _ => heq i
  refine ⟨ν₀, le_antisymm ?_ ?_⟩
  · calc _ ≤ noSaleProb f a b pr := h.noSaleProb_mono hrpr
      _ = noSaleProb f a b pl := hlr.symm
      _ ≤ 1 / 2 := hl
  · calc (1 / 2 : ℝ) ≤ noSaleProb f a b pr := hr
      _ = noSaleProb f a b pl := hlr.symm
      _ ≤ _ := h.noSaleProb_mono hplr

end RegularValues

end Existence

/-! ### Corollaries -/

section Corollaries

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {f : ι → ℝ → ℝ} {a b : ι → ℝ}

namespace RegularValues

variable (h : RegularValues f a b)
include h

/-- **Revenue of a uniform price.** With every price equal to `c`, the buyer pays `c` exactly
when some item is affordable: `R = c (1 - χ)`. -/
theorem expectedRevenue_const (c : ℝ) :
    expectedRevenue f a b (fun _ => c) = c * (1 - noSaleProb f a b (fun _ => c)) := by
  have := h.isProbabilityMeasure
  have hpt : revenue (fun _ : ι => c) =
      ({w : ι → ℝ | ∀ i, w i < c}ᶜ).indicator (fun _ => c) := by
    funext v
    by_cases hv : v ∈ {w : ι → ℝ | ∀ i, w i < c}
    · rw [Set.indicator_of_notMem (by simpa using hv), revenue_eq_zero_of_forall_lt hv]
    · rw [Set.indicator_of_mem (by simpa using hv)]
      have : ∃ j, c ≤ v j := by simpa using hv
      obtain ⟨i, hi⟩ := exists_chooses this
      exact revenue_eq_of_chooses hi
  unfold expectedRevenue noSaleProb
  rw [hpt, integral_indicator_const _ (measurableSet_noSale _).compl, smul_eq_mul,
    probReal_compl_eq_one_sub (measurableSet_noSale _), measureReal_def, mul_comm]

/-- **Theorem 14 of CHK 2008 for strictly regular values, unconditionally.** For a nonempty
set of items with virtual valuations strictly increasing on the support interiors, `ν₁/₂` exists.
The pricing `r(max(0, ν₁/₂))` is a 3-approximation to every real item-price vector. -/
theorem exists_half_and_three_mul_of_strictMono [Nonempty ι]
    (hstrict : ∀ i, StrictMonoOn (h.virtual i) (Ioo (a i) (b i))) :
    ∃ ν₁₂ : ℝ, noSaleProb f a b (fun i => h.reservePrice i ν₁₂) = 1 / 2 ∧
      ∀ q, expectedRevenue f a b q ≤
        3 * expectedRevenue f a b (fun i => h.reservePrice i (max 0 ν₁₂)) := by
  obtain ⟨ν₁₂, hν⟩ := h.exists_noSaleProb_reservePrice_eq_half hstrict
  exact ⟨ν₁₂, hν, h.expectedRevenue_le_three_mul_reservePrice ν₁₂ hν⟩

end RegularValues

/-- **CHK 2008, Theorem 14, as stated.** One unit-demand buyer with nonnegative, independent,
regular item values; `ν₁/₂` with `χ(r(ν₁/₂)) = 1/2`; the pricing `r(max(0, ν₁/₂))` is a
3-approximation to the optimal item pricing: every real price vector earns at most three times
as much. Nonnegativity of the values is the paper's premise; the proof does not use it
(`RegularValues.expectedRevenue_le_three_mul_reservePrice`). -/
@[nolint unusedArguments]
theorem chk_theorem14 (h : RegularValues f a b) (_hnonneg : ∀ i, 0 ≤ a i) (ν₁₂ : ℝ)
    (hν₁₂ : noSaleProb f a b (fun i => h.reservePrice i ν₁₂) = 1 / 2) (q : ι → ℝ) :
    expectedRevenue f a b q ≤
      3 * expectedRevenue f a b (fun i => h.reservePrice i (max 0 ν₁₂)) :=
  h.expectedRevenue_le_three_mul_reservePrice ν₁₂ hν₁₂ q

end Corollaries

end MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing
