/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.CanningsKingman
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.HittingTime

/-!
# Genealogies of resampling particle systems

An interacting particle system with `N` particles per generation, such as sequential Monte Carlo
with resampling, carries a genealogy (Koskela, Jenkins, Johansen and Spanò 2020, Section 2).
Generations are labelled backwards in time: generation `0` is the last one, and the particles of
generation `r + 1` are the parents of those of generation `r`. A realization of the genealogy is a
sequence of parent maps `A : ℕ → Fin N → Fin N`: particle `j` of generation `r` has the parent
`A r j` in generation `r + 1`. We call `r` the step from generation `r` to generation `r + 1`. In
the source's indexing, `A r` is the parental index vector `a_{r+1}`, and its offspring counts
`ν_i = #{j | A r j = i}` (`Cannings.CanningsModel.offspring (A r)`, which sum to `N`) are the counts
`ν_{r+1}` of the particles of generation `r + 1`. The system runs for infinitely many generations.

* `ancestor A m j` is the ancestor in generation `m` of particle `j` of generation `0`.
* `genealogy n A m` is the source's `G_m^{(n,N)}`: the partition of the sample of the first `n`
  particles of generation `0` in which two of them share a block iff they have a common ancestor in
  generation `m`.
* `pairMergerProb f` is `c_N = (N)_2⁻¹ ∑_i (ν_i)_2` for the offspring counts `ν` of a parent
  map `f`: when the children are assigned to the parents uniformly given `ν`, the probability that
  two given distinct children have the same parent. Here `(x)_k = x (x - 1) ⋯ (x - k + 1)` is
  `Nat.descFactorial x k`.
* `multipleMergerBound f` is `D_N = (N (N)_2)⁻¹ ∑_i (ν_i)_2 (ν_i + N⁻¹ ∑_{j ≠ i} ν_j²)`, the
  source's bound on the probability of mergers that involve more than two lineages.
* `timeChange A t` is the random time change `τ_N(t) = min {s ≥ 1 | ∑_{r < s} c_N(A r) ≥ t}`, an
  element of `ℕ∞` that is `⊤` when the partial sums never reach `t`: Mathlib's hitting time
  `MeasureTheory.hittingAfter` of `[t, ∞)` by the partial sums, from time `1`. For random parent
  maps it is a stopping time of every filtration to which the partial sums are adapted
  (`isStoppingTime_timeChange`).
* `windowSum f u v` is the sum of `f r` over the steps `u ≤ r < v`, that is, from generation `u` to
  generation `v`; in the source's indexing of generations it is `∑_{r = u + 1}^{v}`.
* `RandomAssignment μ A` is the source's standing assumption, in the form its proof of Theorem 1
  uses: given the offspring counts of all the steps, the parent maps of distinct steps are
  independent and each is uniform over the parent maps with its offspring counts. This is strictly
  stronger than the source's statement for each generation separately, and fails in general when
  fitness is inherited, as in sequential Monte Carlo (Rubenthaler 2023; Koskela, Jenkins, Johansen
  and Spanò 2024, Section 1).

For `N ≤ 1`, `(N)_2 = 0`, so `c_N = D_N = 0` by the convention `x / 0 = 0`; the source's
quantities concern `N ≥ 2`. The elementary bounds `0 ≤ D_N ≤ c_N ≤ 1` of the source
(proof of Theorem 1) are `multipleMergerBound_nonneg`, `multipleMergerBound_le_pairMergerProb` and
`pairMergerProb_le_one`.

## References

* J. Koskela, P. A. Jenkins, A. M. Johansen and D. Spanò, *Asymptotic genealogies of interacting
  particle systems with an application to sequential Monte Carlo*, Ann. Statist. 48 (2020),
  560–583, Section 2; erratum, Ann. Statist. 50 (2022), 2467–2468. Numbering of the preprint
  arXiv:1804.01811v7.
* S. Rubenthaler, *Counterexample to a transition probability formula for the ancestral process*,
  preprint arXiv:2305.03560 (2023).
* J. Koskela, P. A. Jenkins, A. M. Johansen and D. Spanò, *Genealogical processes of sequential
  Monte Carlo methods and other non-neutral population models under rapid mutation*, preprint
  arXiv:2406.16465v3, Section 1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace Domains.Biology.PopulationGenetics.Coalescent.ResamplingGenealogy

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.Cannings

variable {N : ℕ}

/-! ### Merger probabilities of one generation -/

/-- The **pair-merger probability** `c_N = (N)_2⁻¹ ∑_i (ν_i)_2` of one generation with parent map
`f` (Koskela, Jenkins, Johansen and Spanò 2020, Section 2), where `ν_i = offspring f i` and
`(x)_2 = x (x - 1)`: the number `CanningsModel.pairCount f` of ordered pairs of distinct children
with a common parent, divided by the number `(N)_2` of ordered pairs of distinct children. When the
children are assigned to the parents uniformly given the offspring counts, it is the probability
that two given distinct children have the same parent. For `N ≤ 1`, `(N)_2 = 0` and the value is
`0`. -/
noncomputable def pairMergerProb (f : Fin N → Fin N) : ℝ :=
  CanningsModel.pairCount f / (N.descFactorial 2 : ℝ)

/-- The **multiple-merger bound**
`D_N = (N (N)_2)⁻¹ ∑_i (ν_i)_2 (ν_i + N⁻¹ ∑_{j ≠ i} ν_j²)` of one generation with parent map `f`
(Koskela, Jenkins, Johansen and Spanò 2020, Section 2), where `ν_i = offspring f i` and
`(x)_2 = x (x - 1)`. When the children are assigned to the parents uniformly given the offspring
counts, it is the source's upper bound on the probability that more than two lineages coalesce in
one generation: by its Lemma 1, for large `N`, a transition of the genealogy in which more than two
blocks take part in mergers has probability at most `D_N` times a factor that depends only on the
number of blocks. For `N ≤ 1`, `(N)_2 = 0` and the value is `0`. -/
noncomputable def multipleMergerBound (f : Fin N → Fin N) : ℝ :=
  ((N : ℝ) * (N.descFactorial 2 : ℝ))⁻¹ *
    ∑ i, ((CanningsModel.offspring f i).descFactorial 2 : ℝ) *
      ((CanningsModel.offspring f i : ℝ) +
        (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, (CanningsModel.offspring f j : ℝ) ^ 2)

/-! ### The genealogy of a sample -/

/-- The **ancestor** in generation `m` of particle `j` of generation `0`, for the parent maps `A`
(particle `j` of generation `r` has the parent `A r j` in generation `r + 1`): `ancestor A 0 = id`
and `ancestor A (m + 1) = A m ∘ ancestor A m`. -/
def ancestor (A : ℕ → Fin N → Fin N) : ℕ → Fin N → Fin N
  | 0 => id
  | m + 1 => A m ∘ ancestor A m

open scoped Classical in
/-- The **genealogy** `G_m^{(n,N)}` of a sample of `n` particles of generation `0` at generation `m`
(Koskela, Jenkins, Johansen and Spanò 2020, Section 2): for the parent maps `A`, the partition of
the sample in which `i` and `j` share a block iff they have a common ancestor in generation `m`
(`mem_part_genealogy`). The sample is the first `n` particles of generation `0`, `Fin.castLE`, so
`G_0` is the partition into singletons (`genealogy_zero`). When the sample does not fit in the
population (`N < n`) the value is the partition into singletons by convention; limit theorems as
`N → ∞` do not see it. -/
noncomputable def genealogy (n : ℕ) (A : ℕ → Fin N → Fin N) (m : ℕ) : SamplePartition n :=
  if h : n ≤ N then
    Finpartition.ofSetoid (Setoid.ker fun i : Fin n => ancestor A m (Fin.castLE h i))
  else ⊥

/-! ### The time change -/

/-- The **random time change** `τ_N(t) = min {s ≥ 1 | ∑_{r=1}^{s} c_N(r) ≥ t}` of Koskela, Jenkins,
Johansen and Spanò 2020 (Section 2), driven by the pair-merger probabilities of the parent maps `A`:
in the indexing by steps, the least `s ≥ 1` with `t ≤ ∑_{r < s} pairMergerProb (A r)`. It is the
number of generations back that the genealogy has to be traced for its pair mergers to accumulate
`t`. It is Mathlib's hitting time `MeasureTheory.hittingAfter` of the set `[t, ∞)` by the partial
sums `s ↦ ∑_{r < s} pairMergerProb (A r)`, from time `1`; its value lies in `ℕ∞ = WithTop ℕ` and is
`⊤` when the partial sums never reach `t` (`timeChange_eq_top_iff`). It is `1` for `t ≤ 0`
(`timeChange_of_nonpos`), at least `1` (`one_le_timeChange`) and nondecreasing in `t`
(`timeChange_mono`), and for random parent maps it is a stopping time of every filtration to which
the partial sums are adapted (`isStoppingTime_timeChange`). -/
noncomputable def timeChange (A : ℕ → Fin N → Fin N) (t : ℝ) : ℕ∞ :=
  hittingAfter (fun s (A : ℕ → Fin N → Fin N) => ∑ r ∈ range s, pairMergerProb (A r))
    (Set.Ici t) 1 A

/-- The **sum over a window of generations**: the sum of `f r` over the steps `u ≤ r < v`, where
`f r` belongs to the step from generation `r` to generation `r + 1`. In the indexing of Koskela,
Jenkins, Johansen and Spanò 2020, where the quantity of that step carries the label `r + 1`, it is
`∑_{r = u + 1}^{v}`. Either end may be infinite, and the value is the sum in `ℝ≥0∞`. -/
noncomputable def windowSum (f : ℕ → ℝ≥0∞) (u v : ℕ∞) : ℝ≥0∞ :=
  ∑' r : ℕ, if u ≤ r ∧ (r : ℕ∞) < v then f r else 0

/-! ### The standing assumption -/

/-- **Random assignment**, the standing assumption of Koskela, Jenkins, Johansen and Spanò 2020
(Section 2), in the form that the proof of their Theorem 1 uses. For a probability measure `μ` and
random parent maps `A`, it says that, conditionally on the offspring counts `ν_r = offspring (A r)`
of all the steps `r`, the parent maps `A r` of distinct steps are independent, and each is uniform
over the parent maps with offspring counts `ν_r`. That is, for every finite set `s` of steps and
parent maps `b r`, the conditional probability (`MeasureTheory.condExp` of the indicator) that
`A r = b r` for every `r ∈ s`, given the σ-algebra generated by all the offspring counts, is almost
surely `∏_{r ∈ s} 1[ν_r = offspring (b r)] / #{f | offspring f = offspring (b r)}`.

Background, not part of the definition. The source states the assumption for each generation
(given `ν_t`, the parental index vector `a_t` is uniform over the vectors with these offspring
counts); its proof of Theorem 1 conditions on the offspring counts of all the generations at once,
writing the finite-dimensional distributions of the genealogy as expectations of products of the
transition matrices given the offspring counts. Random assignment implies the statement for each
generation and is strictly stronger. It holds, for instance, when the parent maps of distinct
generations are independent and each has a law invariant under relabelling the children, as in a
Cannings model (`Cannings.CanningsModel`). It fails in general when fitness is inherited, as in
sequential Monte Carlo: a parent with many children tends to be fit, and so do its children, who
then tend to have many children of their own, so the offspring counts of the children carry
information on which parents they descend from. Rubenthaler (2023, arXiv:2305.03560) gives such a
counterexample to the transition formula of the source's proof, and Koskela, Jenkins, Johansen and
Spanò (2024, arXiv:2406.16465v3, Section 1) state that the formula holds when fitness is not
inherited but is incorrect in general. -/
def RandomAssignment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → ℕ → Fin N → Fin N) : Prop :=
  ∀ (s : Finset ℕ) (b : ℕ → Fin N → Fin N),
    μ[{ω | ∀ r ∈ s, A ω r = b r}.indicator fun _ => (1 : ℝ) |
        MeasurableSpace.comap (fun ω r => CanningsModel.offspring (A ω r)) inferInstance] =ᵐ[μ]
      fun ω => ∏ r ∈ s,
        if CanningsModel.offspring (A ω r) = CanningsModel.offspring (b r) then
          ((#{f : Fin N → Fin N | CanningsModel.offspring f = CanningsModel.offspring (b r)} : ℕ) :
            ℝ)⁻¹
        else 0

/-! ### Elementary properties -/

@[simp]
theorem ancestor_zero (A : ℕ → Fin N → Fin N) : ancestor A 0 = id := rfl

@[simp]
theorem ancestor_succ (A : ℕ → Fin N → Fin N) (m : ℕ) :
    ancestor A (m + 1) = A m ∘ ancestor A m := rfl

theorem mem_part_genealogy {n : ℕ} (A : ℕ → Fin N → Fin N) (m : ℕ) (h : n ≤ N) {i j : Fin n} :
    j ∈ (genealogy n A m).part i ↔
      ancestor A m (Fin.castLE h i) = ancestor A m (Fin.castLE h j) := by
  classical
  rw [genealogy, dite_eq_left h]
  convert Finpartition.mem_part_ofSetoid_iff_rel using 1

theorem genealogy_of_lt {n : ℕ} (A : ℕ → Fin N → Fin N) (m : ℕ) (h : N < n) :
    genealogy n A m = ⊥ := by
  rw [genealogy, dite_eq_right (by omega)]

theorem genealogy_zero {n : ℕ} (A : ℕ → Fin N → Fin N) : genealogy n A 0 = ⊥ := by
  by_cases h : n ≤ N
  · refine CanningsKingman.eq_of_mem_part_iff fun i j => ?_
    have hbot : (⊥ : SamplePartition n).part i = {i} :=
      Finpartition.part_eq_of_mem _ (Finpartition.mem_bot_iff.2 ⟨i, mem_univ i, rfl⟩)
        (mem_singleton_self i)
    rw [mem_part_genealogy A 0 h, hbot, mem_singleton, ancestor_zero, id, id,
      (Fin.castLE_injective h).eq_iff, eq_comm]
  · exact genealogy_of_lt A 0 (by omega)

theorem offspring_le (f : Fin N → Fin N) (i : Fin N) : CanningsModel.offspring f i ≤ N := by
  simpa [CanningsModel.offspring] using card_filter_le (univ : Finset (Fin N)) fun c => f c = i

theorem pairMergerProb_nonneg (f : Fin N → Fin N) : 0 ≤ pairMergerProb f :=
  div_nonneg (CanningsModel.pairCount_nonneg f) (Nat.cast_nonneg _)

theorem pairMergerProb_le_one (f : Fin N → Fin N) : pairMergerProb f ≤ 1 := by
  have hsum : ∑ i, (CanningsModel.offspring f i).descFactorial 2 ≤ N.descFactorial 2 := by
    calc ∑ i, (CanningsModel.offspring f i).descFactorial 2
        ≤ ∑ i, (N - 1) * CanningsModel.offspring f i := by
          refine sum_le_sum fun i _ => ?_
          have hle := offspring_le f i
          simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
          exact Nat.mul_le_mul_right _ (by omega)
      _ = N.descFactorial 2 := by
          rw [← mul_sum, CanningsModel.sum_offspring]
          simp [Nat.descFactorial_succ]
  have hcount : CanningsModel.pairCount f = ((∑ i, (CanningsModel.offspring f i).descFactorial 2 :
      ℕ) : ℝ) := by
    simp [CanningsModel.pairCount]
  rw [pairMergerProb, hcount]
  rcases (Nat.zero_le (N.descFactorial 2)).eq_or_lt with h0 | hpos
  · rw [← h0, Nat.cast_zero, div_zero]
    exact zero_le_one
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast hsum

theorem multipleMergerBound_nonneg (f : Fin N → Fin N) : 0 ≤ multipleMergerBound f := by
  unfold multipleMergerBound
  positivity

theorem multipleMergerBound_le_pairMergerProb (f : Fin N → Fin N) :
    multipleMergerBound f ≤ pairMergerProb f := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [multipleMergerBound, pairMergerProb, CanningsModel.pairCount]
  unfold multipleMergerBound pairMergerProb CanningsModel.pairCount
  set ν := CanningsModel.offspring f
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  -- Each factor `ν_i + N⁻¹ ∑_{j ≠ i} ν_j²` is at most `N`.
  have hfac : ∀ i, (ν i : ℝ) + (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, (ν j : ℝ) ^ 2 ≤ N := by
    intro i
    have hsq : ∑ j ∈ univ.erase i, (ν j : ℝ) ^ 2 ≤ N * ∑ j ∈ univ.erase i, (ν j : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      have : (ν j : ℝ) ≤ N := by exact_mod_cast offspring_le f j
      nlinarith [(Nat.cast_nonneg (ν j) : (0 : ℝ) ≤ ν j)]
    have htot : (ν i : ℝ) + ∑ j ∈ univ.erase i, (ν j : ℝ) = N := by
      rw [add_sum_erase univ (fun j => (ν j : ℝ)) (mem_univ i)]
      exact_mod_cast CanningsModel.sum_offspring f
    have : (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, (ν j : ℝ) ^ 2 ≤ ∑ j ∈ univ.erase i, (ν j : ℝ) := by
      rw [inv_mul_le_iff₀ hNr]
      exact hsq
    linarith
  have key : ∑ i, ((ν i).descFactorial 2 : ℝ) *
      ((ν i : ℝ) + (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, (ν j : ℝ) ^ 2) ≤
      N * ∑ i, ((ν i).descFactorial 2 : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm (N : ℝ)]
    exact mul_le_mul_of_nonneg_left (hfac i) (Nat.cast_nonneg _)
  have hD : (0 : ℝ) ≤ (N.descFactorial 2 : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  rw [div_eq_inv_mul, mul_inv, mul_comm (N : ℝ)⁻¹, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD
  rw [inv_mul_le_iff₀ hNr]
  exact key

theorem one_le_timeChange (A : ℕ → Fin N → Fin N) (t : ℝ) : 1 ≤ timeChange A t :=
  le_hittingAfter (n := 1) A

theorem timeChange_le_iff (A : ℕ → Fin N → Fin N) (t : ℝ) (s : ℕ) :
    timeChange A t ≤ s ↔ ∃ j ∈ Set.Icc 1 s, t ≤ ∑ r ∈ range j, pairMergerProb (A r) :=
  hittingAfter_le_iff

theorem timeChange_eq_top_iff (A : ℕ → Fin N → Fin N) (t : ℝ) :
    timeChange A t = ⊤ ↔ ∀ j, 1 ≤ j → ∑ r ∈ range j, pairMergerProb (A r) < t :=
  hittingAfter_eq_top_iff.trans (forall₂_congr fun _ _ => Set.notMem_Ici)

theorem timeChange_of_nonpos (A : ℕ → Fin N → Fin N) {t : ℝ} (ht : t ≤ 0) :
    timeChange A t = 1 :=
  le_antisymm (hittingAfter_le_of_mem le_rfl
      (by simpa using ht.trans (pairMergerProb_nonneg (A 0))))
    (one_le_timeChange A t)

theorem timeChange_mono (A : ℕ → Fin N → Fin N) : Monotone (timeChange A) :=
  fun _ _ hst => hittingAfter_anti _ 1 (Set.Ici_subset_Ici.2 hst) A

theorem isStoppingTime_timeChange {Ω : Type*} {mΩ : MeasurableSpace Ω} {f : Filtration ℕ mΩ}
    {A : Ω → ℕ → Fin N → Fin N}
    (hA : Adapted f fun s ω => ∑ r ∈ range s, pairMergerProb (A ω r)) (t : ℝ) :
    IsStoppingTime f fun ω => timeChange (A ω) t :=
  hA.isStoppingTime_hittingAfter measurableSet_Ici

theorem windowSum_coe (f : ℕ → ℝ≥0∞) (u v : ℕ) :
    windowSum f u v = ∑ r ∈ Ico u v, f r := by
  rw [windowSum, tsum_eq_sum (s := Ico u v) fun r hr => ?_]
  · refine sum_congr rfl fun r hr => ?_
    rw [mem_Ico] at hr
    rw [ite_eq_left ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩]
  · rw [mem_Ico] at hr
    rw [ite_eq_right fun h => hr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩]

end Domains.Biology.PopulationGenetics.Coalescent.ResamplingGenealogy
