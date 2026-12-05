/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Distributions.BinomialEventCount
public import MathlibExt.Probability.Statistics.ExactTests.BinomialTest

/-!
# The PhyC branch-length null for phenotype-associated convergent mutations

The phylogenetic convergence test (PhyC) of Farhat et al. asks whether the independent mutation
events at a target (a nucleotide site, a gene or an intergenic region) fall on the
phenotype-positive ("resistant") branches of a reconstructed phylogeny more often than chance
allows. Here a finite type `β` indexes the branches, `ℓ : β → ℝ` gives their lengths, and a
`Finset` `R` of branches holds the resistant ones; the sensitive branches are its complement `Rᶜ`.
The tree length is `L = totalLength ℓ = ∑ b, ℓ b`, the length of a branch set `S` is
`branchSetLength ℓ S`, and `resistantFraction ℓ R` is `L_R / L`.

Under the null (`IsBranchLengthNull ℓ μ Y`), measurable random placements `Y i`, `i : Fin n`, put
the `n` events on branches, mutually independently, each on branch `b` with probability `ℓ b / L`.
The number `X` of events on resistant branches is the `hitCount R` of the placements. For
nonnegative lengths `X` has the binomial law with `n` trials and success probability `L_R / L`, and
the one-sided p-value `P(X ≥ x)` of `x` observed resistant events is the binomial upper tail
`phycPValue ℓ R n x`.

## Main definitions

* `totalLength ℓ`, `branchSetLength ℓ S`, `resistantFraction ℓ R`: `L`, `L_S` and `L_R / L`.
* `hitCount S a`: the number of events, placed on branches by `a : Fin n → β`, that land in `S`.
* `phycPValue ℓ R n x`: the binomial upper tail `∑_{x ≤ k ≤ n} C(n, k) p ^ k (1 - p) ^ (n - k)`
  at `p = L_R / L`.
* `IsBranchLengthNull ℓ μ Y`: the null for placements `Y : Fin n → Ω → β` under a measure `μ`.
* `branchLaw ℓ`, `nullMeasure ℓ n`: the measure on branches with mass `ENNReal.ofReal (ℓ b / L)`
  at each branch `b`, and the product of `n` copies of it on placements `Fin n → β`.

## Main results

* `IsBranchLengthNull.measureReal_preimage`: one event lands in a branch set `S` with probability
  `L_S / L`.
* `IsBranchLengthNull.hasLaw_hitCount`: for nonnegative lengths, the number of events on resistant
  branches has the law `binomial n (L_R / L)`.
* `IsBranchLengthNull.measureReal_hitCount_eq`: that number equals `k` with probability
  `C(n, k) (L_R / L) ^ k (1 - L_R / L) ^ (n - k)`.
* `IsBranchLengthNull.measureReal_le_hitCount`: that number is at least `x` with probability
  `phycPValue ℓ R n x`.
* `IsBranchLengthNull.measureReal_le_hitCount_and_hitCount_compl_le`: with `n = x + y` events,
  the source's event "at least `x` events on resistant and at most `y` on sensitive branches" has
  the same probability.
* `IsBranchLengthNull.isValidPValue_phycPValue`: for nonnegative lengths, the p-value at the
  observed count is valid: it is at most `s` with probability at most `s`, for `s ∈ [0, 1]`.
* `isBranchLengthNull_nullMeasure`: for nonnegative lengths with positive total, the coordinates
  of `nullMeasure ℓ n` satisfy the null.

## Source and derived content

In their description of the PhyC test, Farhat et al. redistribute the observed `x + y` events onto
the tree at random, in proportion to branch length, and estimate the p-value from 10,000
redistributions. The binomial law and its closed-form tail are derived here, as the roadmap page
states them: they are the exact null probabilities of independent placements. The page assumes
`ℓ_b > 0`; the results need at most `ℓ_b ≥ 0` (with a positive total for the product model), and
`totalLength_pos` gives a positive total from the page's hypothesis.

## References

* M. R. Farhat, B. J. Shapiro, K. J. Kieser, et al., *Genomic analysis identifies targets of
  convergent positive selection in drug-resistant Mycobacterium tuberculosis*, Nature Genetics 45
  (2013), 1183–1189 (PMC3887553): the description of the PhyC test ("we designed a phylogenetic
  convergence test (phyC)"), which the PMC copy places in the introduction, before Results, and
  Online Methods ("Phylogenetic convergence test for selection (PhyC)").
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.Statistics.ExactTests MathlibExt.Probability.Statistics.MultipleTesting

namespace Domains.Biology.Phylogenetics.PhyCConvergenceTest

variable {β : Type*} [Fintype β]

/-- The **tree length** `L = ∑_b ℓ b` of the branch lengths `ℓ : β → ℝ` over the finite branch
type `β`.

Source: Farhat et al. (2013), description of the PhyC test (hits fall on branches in proportion to
their length). -/
def totalLength (ℓ : β → ℝ) : ℝ :=
  ∑ b, ℓ b

/-- The **length of a branch set** `S : Finset β`, `L_S = ∑_{b ∈ S} ℓ b`, for the branch lengths
`ℓ : β → ℝ`.

Source: Farhat et al. (2013), description of the PhyC test. -/
def branchSetLength (ℓ : β → ℝ) (S : Finset β) : ℝ :=
  ∑ b ∈ S, ℓ b

/-- The **resistant fraction** `L_R / L` of the tree: the length `branchSetLength ℓ R` of the
resistant branch set `R : Finset β` divided by the tree length `totalLength ℓ`, for the branch
lengths `ℓ : β → ℝ`, with Lean's convention `x / 0 = 0` when the tree length is `0`.

Source: the roadmap page's success probability `L_R / L`, derived from Farhat et al. (2013),
description of the PhyC test. -/
noncomputable def resistantFraction (ℓ : β → ℝ) (R : Finset β) : ℝ :=
  branchSetLength ℓ R / totalLength ℓ

/-- The **hit count** of a branch set `S : Finset β` under a placement `a : Fin n → β` of `n`
mutation events on the branches: the number `#{i | a i ∈ S}` of events placed on a branch of `S`.

Source: Farhat et al. (2013), description of the PhyC test (`x` hits on resistant and `y` on
sensitive branches). -/
def hitCount [DecidableEq β] (S : Finset β) {n : ℕ} (a : Fin n → β) : ℕ :=
  (univ.filter fun i => a i ∈ S).card

/-- The **PhyC p-value** of `x` events on the resistant branch set `R : Finset β` among `n`
events, for the branch lengths `ℓ : β → ℝ`: the binomial upper tail
`binomTail n x p = ∑_{x ≤ k ≤ n} C(n, k) p ^ k (1 - p) ^ (n - k)` at the resistant fraction
`p = resistantFraction ℓ R`, an empty sum when `x > n`.

Source: the roadmap page's one-sided p-value `P(X ≥ x)` in closed form (derived: Farhat et al.
(2013), Online Methods, estimate it from 10,000 redistributions). -/
noncomputable def phycPValue (ℓ : β → ℝ) (R : Finset β) (n x : ℕ) : ℝ :=
  binomTail n x (resistantFraction ℓ R)

/-- **The PhyC branch-length null.** Random placements `Y : Fin n → Ω → β` of `n` mutation events
on the branches `β`, defined on a measurable space `Ω` with a measure `μ`, satisfy the null for
the branch lengths `ℓ : β → ℝ` when every `Y i` is measurable, the `Y i` are mutually independent
under `μ`, and every event `i` lands on every branch `b` with probability
`μ.real (Y i ⁻¹' {b}) = ℓ b / totalLength ℓ`.

Source: Farhat et al. (2013), description of the PhyC test ("we redistributed the x + y hits onto
the phylogeny, with branches receiving hits at random, in proportion to their length"). -/
structure IsBranchLengthNull [MeasurableSpace β] {Ω : Type*} [MeasurableSpace Ω] (ℓ : β → ℝ)
    (μ : Measure Ω) {n : ℕ} (Y : Fin n → Ω → β) : Prop where
  /-- Every placement `Y i` is measurable. -/
  measurable : ∀ i, Measurable (Y i)
  /-- The placements `Y i` are mutually independent under `μ`. -/
  indep : iIndepFun Y μ
  /-- Every event `i` lands on every branch `b` with probability `ℓ b / totalLength ℓ`. -/
  measureReal_preimage_singleton : ∀ i b, μ.real (Y i ⁻¹' {b}) = ℓ b / totalLength ℓ

/-- The **branch law** of the branch lengths `ℓ : β → ℝ`: the measure
`∑_b ENNReal.ofReal (ℓ b / totalLength ℓ) • Measure.dirac b` on the branches `β`.

Source: Farhat et al. (2013), description of the PhyC test (each hit lands on a branch with
probability proportional to its length). -/
noncomputable def branchLaw [MeasurableSpace β] (ℓ : β → ℝ) : Measure β :=
  ∑ b, ENNReal.ofReal (ℓ b / totalLength ℓ) • Measure.dirac b

/-- The **null measure** of `n` events for the branch lengths `ℓ : β → ℝ`: the product measure
`Measure.pi` of `n` copies of `branchLaw ℓ` on the placements `Fin n → β`.

Source: the roadmap page's null, in which the `n` events are placed independently (derived product
form of Farhat et al. (2013), description of the PhyC test). -/
noncomputable def nullMeasure [MeasurableSpace β] (ℓ : β → ℝ) (n : ℕ) : Measure (Fin n → β) :=
  Measure.pi fun _ => branchLaw ℓ

/-- **The resistant fraction is a probability.** For branch lengths `ℓ : β → ℝ` that are all
nonnegative (`hℓ : ∀ b, 0 ≤ ℓ b`) and every branch set `R : Finset β`, the resistant fraction
`resistantFraction ℓ R` lies in the unit interval `[0, 1]`.

Source: derived; the roadmap page uses `L_R / L` as a success probability. -/
theorem resistantFraction_mem_unitInterval {ℓ : β → ℝ} (hℓ : ∀ b, 0 ≤ ℓ b) (R : Finset β) :
    resistantFraction ℓ R ∈ unitInterval := by
  have hR : 0 ≤ branchSetLength ℓ R := sum_nonneg fun b _ => hℓ b
  have hRL : branchSetLength ℓ R ≤ totalLength ℓ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ R) fun b _ _ => hℓ b
  rcases (hR.trans hRL).eq_or_lt with hL | hL
  · simp [resistantFraction, ← hL]
  · exact ⟨div_nonneg hR hL.le, (div_le_one hL).2 hRL⟩

/-- **The page's tree has positive length.** If the branch type `β` is nonempty and every branch
length is positive (`hℓ : ∀ b, 0 < ℓ b`, the roadmap page's hypothesis `ℓ_b > 0`), then the tree
length is positive: `0 < totalLength ℓ`.

Source: derived from the roadmap page's hypothesis `ℓ_b > 0`. -/
theorem totalLength_pos [Nonempty β] {ℓ : β → ℝ} (hℓ : ∀ b, 0 < ℓ b) : 0 < totalLength ℓ :=
  sum_pos (fun b _ => hℓ b) univ_nonempty

/-- **Every event is on a branch of `S` or of its complement.** For every branch set
`S : Finset β` and every placement `a : Fin n → β` of `n` events,
`hitCount S a + hitCount Sᶜ a = n`.

Source: Farhat et al. (2013), description of the PhyC test (`x` resistant and `y` sensitive hits,
`x + y` in all). -/
theorem hitCount_add_hitCount_compl [DecidableEq β] (S : Finset β) {n : ℕ} (a : Fin n → β) :
    hitCount S a + hitCount Sᶜ a = n := by
  simp only [hitCount, mem_compl]
  rw [card_filter_add_card_filter_not]
  simp

/-- **Mass of a branch under the branch law.** On a branch type `β` whose singletons are
measurable, for every branch length function `ℓ : β → ℝ` and every branch `b`,
`branchLaw ℓ {b} = ENNReal.ofReal (ℓ b / totalLength ℓ)`.

Source: Farhat et al. (2013), description of the PhyC test (hits land on a branch in proportion to
its length). -/
theorem branchLaw_singleton [MeasurableSpace β] [MeasurableSingletonClass β] (ℓ : β → ℝ)
    (b : β) : branchLaw ℓ {b} = ENNReal.ofReal (ℓ b / totalLength ℓ) := by
  classical
  simp [branchLaw, Set.indicator_apply]

/-- **The branch law is a probability measure.** If the branch lengths `ℓ : β → ℝ` are all
nonnegative (`hℓ : ∀ b, 0 ≤ ℓ b`) and the tree length is positive (`hL : 0 < totalLength ℓ`), then
`branchLaw ℓ` is a probability measure.

Source: derived from Farhat et al. (2013), description of the PhyC test. -/
theorem isProbabilityMeasure_branchLaw [MeasurableSpace β] {ℓ : β → ℝ} (hℓ : ∀ b, 0 ≤ ℓ b)
    (hL : 0 < totalLength ℓ) : IsProbabilityMeasure (branchLaw ℓ) := by
  constructor
  simp only [branchLaw, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => div_nonneg (hℓ b) hL.le, ← sum_div,
    ← totalLength, div_self hL.ne', ENNReal.ofReal_one]

namespace IsBranchLengthNull

variable [MeasurableSpace β] [MeasurableSingletonClass β] {Ω : Type*} [MeasurableSpace Ω]
  {ℓ : β → ℝ} {μ : Measure Ω} {n : ℕ} {Y : Fin n → Ω → β}

/-- **One event lands in a branch set with probability proportional to its length.** On a branch
type `β` whose singletons are measurable, if the placements `Y : Fin n → Ω → β` on a measurable
space `Ω` satisfy the PhyC null for the branch lengths `ℓ : β → ℝ` under a measure `μ` on `Ω`
(`h : IsBranchLengthNull ℓ μ Y`), then for every event `i : Fin n` and every branch set
`S : Finset β`,
`μ.real (Y i ⁻¹' S) = branchSetLength ℓ S / totalLength ℓ`.

Source: derived from Farhat et al. (2013), description of the PhyC test. -/
theorem measureReal_preimage (h : IsBranchLengthNull ℓ μ Y) (i : Fin n) (S : Finset β) :
    μ.real (Y i ⁻¹' S) = branchSetLength ℓ S / totalLength ℓ := by
  have := h.indep.isProbabilityMeasure
  rw [← sum_measureReal_preimage_singleton S fun b _ => h.measurable i (measurableSet_singleton b),
    branchSetLength, sum_div]
  exact sum_congr rfl fun b _ => h.measureReal_preimage_singleton i b

/-- **The events of landing in a branch set are independent.** On a branch type `β` whose
singletons are measurable, if the placements `Y : Fin n → Ω → β` on a measurable space `Ω`
satisfy the PhyC null for the branch lengths `ℓ : β → ℝ` under a measure `μ` on `Ω`
(`h : IsBranchLengthNull ℓ μ Y`), then for every branch set `S : Finset β` the events
`Y i ⁻¹' S`, `i : Fin n`, are mutually independent under `μ`.

Source: derived from Farhat et al. (2013), description of the PhyC test. -/
theorem iIndepSet_preimage (h : IsBranchLengthNull ℓ μ Y) (S : Finset β) :
    iIndepSet (fun i => Y i ⁻¹' S) μ := by
  rw [iIndepSet_iff_meas_biInter fun i => h.measurable i S.measurableSet]
  intro s
  exact h.indep.measure_inter_preimage_eq_mul s (sets := fun _ => (S : Set β))
    fun i _ => S.measurableSet

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace Ω] in
/-- The number of events `i` with `Y i ω ∈ S` is the hit count of `S` at `ω`. -/
private lemma ncard_preimage_eq_hitCount [DecidableEq β] (S : Finset β) (ω : Ω) :
    {i | ω ∈ Y i ⁻¹' S}.ncard = hitCount S (fun i => Y i ω) := by
  rw [hitCount, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- **Mass function of the resistant hit count.** On a branch type `β` whose singletons are
measurable, if the placements `Y : Fin n → Ω → β` on a measurable space `Ω` satisfy the PhyC null
for the branch lengths `ℓ : β → ℝ` under a measure `μ` on `Ω` (`h : IsBranchLengthNull ℓ μ Y`),
then for every resistant branch set `R : Finset β` and every `k : ℕ`, exactly `k` of the `n`
events land on resistant branches with probability
`μ.real {ω | hitCount R (fun i => Y i ω) = k} = C(n, k) p ^ k (1 - p) ^ (n - k)`, where
`p = resistantFraction ℓ R`, `C(n, k) = 0` for `k > n` and `n - k` is truncated at `0`.

Source: the roadmap page's binomial law, derived from Farhat et al. (2013), description of the PhyC
test. -/
theorem measureReal_hitCount_eq [DecidableEq β] (h : IsBranchLengthNull ℓ μ Y) (R : Finset β)
    (k : ℕ) :
    μ.real {ω | hitCount R (fun i => Y i ω) = k} =
      n.choose k * resistantFraction ℓ R ^ k * (1 - resistantFraction ℓ R) ^ (n - k) := by
  have e := (h.iIndepSet_preimage R).measureReal_ncard_eq (p := resistantFraction ℓ R)
    (fun i => h.measurable i R.measurableSet) (fun i => h.measureReal_preimage i R) k
  simpa only [ncard_preimage_eq_hitCount] using e

/-- **The resistant hit count is binomial.** On a branch type `β` whose singletons are measurable,
if the placements `Y : Fin n → Ω → β` on a measurable space `Ω` satisfy the PhyC null for the
branch lengths `ℓ : β → ℝ` under a measure `μ` on `Ω` (`h : IsBranchLengthNull ℓ μ Y`) and the
branch lengths are all nonnegative (`hℓ : ∀ b, 0 ≤ ℓ b`), then for every resistant branch set
`R : Finset β` the number
`ω ↦ hitCount R (fun i => Y i ω)` of events on resistant branches has the binomial law
`binomial n p` with `p = resistantFraction ℓ R = L_R / L`.

Source: the roadmap page's law `X ∼ Binomial(n, L_R / L)`, derived from Farhat et al. (2013),
description of the PhyC test. -/
theorem hasLaw_hitCount [DecidableEq β] (h : IsBranchLengthNull ℓ μ Y) (hℓ : ∀ b, 0 ≤ ℓ b)
    (R : Finset β) :
    HasLaw (fun ω => hitCount R (fun i => Y i ω))
      (binomial n ⟨resistantFraction ℓ R, resistantFraction_mem_unitInterval hℓ R⟩) μ := by
  have e := (h.iIndepSet_preimage R).hasLaw_ncard_binomial
    (q := ⟨resistantFraction ℓ R, resistantFraction_mem_unitInterval hℓ R⟩)
    (fun i => h.measurable i R.measurableSet) (fun i => h.measureReal_preimage i R)
  simpa only [ncard_preimage_eq_hitCount] using e

/-- **The PhyC p-value is the null probability of at least `x` resistant events.** On a branch
type `β` whose singletons are measurable, if the placements `Y : Fin n → Ω → β` on a measurable
space `Ω` satisfy the PhyC null for the branch lengths `ℓ : β → ℝ` under a measure `μ` on `Ω`
(`h : IsBranchLengthNull ℓ μ Y`), then for every resistant branch set `R : Finset β` and every
`x : ℕ`,
`μ.real {ω | x ≤ hitCount R (fun i => Y i ω)} = phycPValue ℓ R n x`.

Source: the roadmap page's one-sided p-value `P(X ≥ x)`, derived from Farhat et al. (2013),
description of the PhyC test. -/
theorem measureReal_le_hitCount [DecidableEq β] (h : IsBranchLengthNull ℓ μ Y) (R : Finset β)
    (x : ℕ) : μ.real {ω | x ≤ hitCount R (fun i => Y i ω)} = phycPValue ℓ R n x := by
  have e := (h.iIndepSet_preimage R).measureReal_le_ncard (p := resistantFraction ℓ R)
    (fun i => h.measurable i R.measurableSet) (fun i => h.measureReal_preimage i R) x
  simpa only [ncard_preimage_eq_hitCount, phycPValue] using e

/-- **The source's event has the same probability.** On a branch type `β` whose singletons are
measurable, if the placements `Y : Fin n → Ω → β` on a measurable space `Ω` satisfy the PhyC null
for the branch lengths `ℓ : β → ℝ` under a measure `μ` on `Ω` (`h : IsBranchLengthNull ℓ μ Y`)
and the number of events is `n = x + y` for `x y : ℕ` (`hn`), then for every resistant branch set
`R : Finset β` the probability that at least `x` events land on resistant branches and at most `y`
on sensitive branches (those of `Rᶜ`) is
`μ.real {ω | x ≤ hitCount R (fun i => Y i ω) ∧ hitCount Rᶜ (fun i => Y i ω) ≤ y} =
phycPValue ℓ R n x`.

Source: Farhat et al. (2013), Online Methods (the proportion of redistributions with at least `x`
resistant and at most `y` sensitive branches). -/
theorem measureReal_le_hitCount_and_hitCount_compl_le [DecidableEq β]
    (h : IsBranchLengthNull ℓ μ Y) (R : Finset β) {x y : ℕ} (hn : n = x + y) :
    μ.real {ω | x ≤ hitCount R (fun i => Y i ω) ∧ hitCount Rᶜ (fun i => Y i ω) ≤ y} =
      phycPValue ℓ R n x := by
  rw [← h.measureReal_le_hitCount R x]
  congr 1
  ext ω
  have := hitCount_add_hitCount_compl R (fun i => Y i ω)
  simp only [Set.mem_ofPred_eq]
  omega

/-- **The PhyC p-value is valid.** On a branch type `β` whose singletons are measurable, if the
placements `Y : Fin n → Ω → β` on a measurable space `Ω` satisfy the PhyC null for the branch
lengths `ℓ : β → ℝ` under a measure `μ` on `Ω` (`h : IsBranchLengthNull ℓ μ Y`) and the branch
lengths are all nonnegative (`hℓ : ∀ b, 0 ≤ ℓ b`), then for every resistant branch set
`R : Finset β` the p-value
`ω ↦ phycPValue ℓ R n (hitCount R (fun i => Y i ω))` at the observed count is valid
(`IsValidPValue`): for every `s ∈ [0, 1]`, it is at most `s` with `μ`-measure at most `s`.

Source: derived; Farhat et al. (2013), Online Methods, require a SNP's p-value to be below `0.05`
under every phylogeny and ancestral reconstruction method to call it a candidate. -/
theorem isValidPValue_phycPValue [DecidableEq β] (h : IsBranchLengthNull ℓ μ Y)
    (hℓ : ∀ b, 0 ≤ ℓ b) (R : Finset β) :
    IsValidPValue μ (fun ω => phycPValue ℓ R n (hitCount R (fun i => Y i ω))) := by
  convert isValidPValue_upperTailPValue (h.hasLaw_hitCount hℓ R) using 1
  funext ω
  rw [upperTailPValue, upperTail_binomial, phycPValue]

end IsBranchLengthNull

/-- **The null is realized by the product of branch laws.** On a branch type `β` whose singletons
are measurable, if the branch lengths `ℓ : β → ℝ` are all nonnegative (`hℓ : ∀ b, 0 ≤ ℓ b`) and
the tree length is positive (`hL : 0 < totalLength ℓ`), then for every `n : ℕ` the coordinate
placements `fun i a => a i` on `Fin n → β` satisfy the PhyC null for `ℓ` under `nullMeasure ℓ n`.

Source: derived from Farhat et al. (2013), description of the PhyC test. -/
theorem isBranchLengthNull_nullMeasure [MeasurableSpace β] [MeasurableSingletonClass β]
    {ℓ : β → ℝ} (hℓ : ∀ b, 0 ≤ ℓ b) (hL : 0 < totalLength ℓ) (n : ℕ) :
    IsBranchLengthNull ℓ (nullMeasure ℓ n) (fun i a => a i) := by
  have := isProbabilityMeasure_branchLaw hℓ hL
  refine ⟨fun i => measurable_pi_apply i, ?_, fun i b => ?_⟩
  · exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  · have hmp : (Measure.pi fun _ : Fin n => branchLaw ℓ) ((fun a : Fin n → β => a i) ⁻¹' {b}) =
        branchLaw ℓ {b} :=
      (measurePreserving_eval (fun _ : Fin n => branchLaw ℓ) i).measure_preimage
        (measurableSet_singleton b).nullMeasurableSet
    rw [measureReal_def, nullMeasure, hmp, branchLaw_singleton,
      ENNReal.toReal_ofReal (div_nonneg (hℓ b) hL.le)]

end Domains.Biology.Phylogenetics.PhyCConvergenceTest
