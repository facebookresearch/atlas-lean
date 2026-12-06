/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWLStabilization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Module.ULift

/-!
# Aggregation limits of mean, max, and ReLU-sum message passing

This file states the aggregation-limit results for mean, coordinatewise-max, and
ReLU-sum message-passing graph neural networks, in the setting of Lemma 7 and
Corollaries 8-9 of Xu, Hu, Leskovec and Jegelka, *How Powerful are Graph Neural
Networks?*, ICLR 2019. Mean aggregation sees only the neighbor feature
distribution (`SameDistribution`), max aggregation sees only the neighbor feature
support (`SameSupport`), and ReLU-sum aggregation confuses some pair of distinct
strictly positive multisets. All update (combine) functions are arbitrary idealized
functions; no finite multilayer perceptron result is claimed.

## Main results

- `SameDistribution`: `X₁` is empty iff `X₂` is empty, and `X₂.card` copies of
  `X₁` equal `X₁.card` copies of `X₂`; needs no hypotheses.
- `sameDistribution_iff_count_div`: distributional equality unfolds to equal
  normalized counts, under `DecidableEq X`.
- `sameDistribution_nsmul`: scaling a multiset by `k` preserves its distribution,
  under `0 < k`.
- `SameSupport`: support equality of two multisets; needs no hypotheses.
- `SameDistribution.sameSupport`: same distribution implies same support, under
  `SameDistribution X₁ X₂`.
- `meanAgg`: mean aggregation over `AddCommMonoid E` with `Module ℝ E`; needs no
  nonemptiness hypothesis.
- `vecMax`: coordinatewise max for any encoder, multiset, and coordinate; needs no
  hypotheses.
- `vecMax_isGreatest`: the coordinatewise max is attained, for nonempty multisets
  (`M ≠ 0`).
- `vecRelu`: coordinatewise ReLU for any vector and coordinate; needs no hypotheses.
- `reluSumAgg`: ReLU-sum aggregation over `AddCommMonoid E` with `Module ℝ E`.
- `meanLayer`: mean layer with an idealized combine; needs `AddCommMonoid E` and
  `Module ℝ E`.
- `maxLayer`: max layer with an idealized combine; needs no algebraic hypotheses.
- `reluSumLayer`: ReLU-sum layer with an idealized combine; needs `AddCommMonoid E`
  and `Module ℝ E`.
- `reluSumAgg_eq_vecRelu_sum`: ReLU-sum commutes with sums whose members are
  nonnegative multiples of one vector, over `AddCommMonoid E` with `Module ℝ E`.
- `exists_ne_multisets_reluSumAgg_eq`: for every finite input dimension,
  dimension zero included, one pair of distinct strictly positive multisets
  collides under every finite output width and every bias-free linear map
  followed by coordinatewise ReLU and sum; needs no hypotheses.
- `exists_wlDistinguishesAt_reluSumLayer_graphEmbedding_eq`: for every finite
  input dimension, dimension zero included, one 1-WL-distinguished 6-vertex
  graph pair with fixed raw initial feature maps has equal depth-1 embeddings
  for every finite output width, bias-free linear map, combine, tail, and
  readout; needs no hypotheses, and concludes the WL distinguishing at round 1.
- `meanAgg_eq_of_sameDistribution`: mean aggregation agrees on same-distribution
  pairs, under `AddCommMonoid E`, `Module ℝ E`, and `SameDistribution X₁ X₂`.
- `exists_meanAgg_eq_iff_sameDistribution`: over a countable type, some real encoder
  detects exactly same-distribution pairs; needs `Countable X`.
- `exists_vec_meanAgg_eq_iff_sameDistribution`: over a countable type in positive
  dimension, some vector encoder detects exactly same-distribution pairs; needs
  `Countable X` and `NeZero n`.
- `IsDistributionInvariant`: layer invariance across same-distribution inputs; needs
  no hypotheses.
- `isDistributionInvariant_meanLayer`: mean layers are distribution invariant, under
  `AddCommMonoid E` and `Module ℝ E`.
- `IsCommonDistributionEquitable`: common colorings with equal multisets of
  vertex colors, plus matching initials and same-distribution neighborhoods
  for vertex pairs of equal color only; needs `Fintype` vertex types and
  `DecidableRel` adjacency on both graphs.
- `graphEmbedding_eq_of_isCommonDistributionEquitable`: equal embeddings under
  below-depth per-layer distribution invariance and a common
  distribution-equitable pair, with shared layers, encoder, depth, and readout,
  over finite vertex types with decidable adjacency.
- `exists_wlDistinguishesAt_isDistributionInvariant_graphEmbedding_eq`: 4-vertex
  graphs distinguished by 1-WL at every positive depth with equal embeddings under
  all distribution-invariant layers, encoders, depths, and readouts.
- `vecMax_eq_of_sameSupport`: max aggregation agrees on same-support pairs, under
  `SameSupport X₁ X₂`.
- `exists_vecMax_eq_iff_sameSupport`: over a countable type, some sequence encoder
  detects exactly same-support pairs; needs `Countable X`.
- `not_exists_fin_vecMax_eq_iff_sameSupport`: over an infinite type, no
  finite-dimensional encoder detects exactly same-support pairs; needs `Infinite X`,
  for every dimension.
- `IsSupportInvariant`: layer invariance across same-support inputs; needs no
  hypotheses.
- `isSupportInvariant_maxLayer`: max layers are support invariant; needs no
  algebraic hypotheses.
- `IsSupportInvariant.isDistributionInvariant`: support invariance implies
  distribution invariance, under `IsSupportInvariant layer`.
- `IsCommonSupportEquitable`: common colorings with equal multisets of
  vertex colors, plus matching initials and same-support neighborhoods for
  vertex pairs of equal color only; needs `Fintype` vertex types and
  `DecidableRel` adjacency on both graphs.
- `graphEmbedding_eq_of_isCommonSupportEquitable`: equal embeddings under
  below-depth per-layer support invariance and a common support-equitable pair,
  with shared layers, encoder, depth, and readout, over finite vertex types with
  decidable adjacency.
- `exists_distributionInvariant_separates_isSupportInvariant_graphEmbedding_eq`: 4-vertex graphs
  distinguished by 1-WL at every positive depth, separated by some
  distribution-invariant depth-1 network yet confused by every support-invariant
  network at every depth.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

universe u

variable {V : Type*} [Fintype V]
variable {W : Type*} [Fintype W]

/-- Two multisets have the same distribution when `X₁` is empty iff `X₂` is empty,
and taking `X₂.card` copies of `X₁` equals taking `X₁.card` copies of `X₂`. This
cross multiplication is not an integer-multiple requirement between `X₁` and `X₂`;
the empty-iff is necessary since cross multiplication alone holds whenever either
multiset is empty. Needs no hypotheses. -/
def SameDistribution {X : Type*} (X₁ X₂ : Multiset X) : Prop :=
  (X₁ = 0 ↔ X₂ = 0) ∧ X₂.card • X₁ = X₁.card • X₂

/-- Under decidable equality, same distribution holds iff every element has equal
normalized counts in both multisets; the empty multiset has normalized count zero
at every feature by the rational division-by-zero convention. Hypothesis:
`DecidableEq X`. -/
theorem sameDistribution_iff_count_div {X : Type*} [DecidableEq X] (X₁ X₂ : Multiset X) :
    SameDistribution X₁ X₂ ↔
      ∀ x : X, (X₁.count x : ℚ) / (X₁.card : ℚ) = (X₂.count x : ℚ) / (X₂.card : ℚ) := by
  constructor
  · intro h x
    obtain ⟨hempty, hcard⟩ := h
    have hcount := congrArg (Multiset.count x) hcard
    rw [Multiset.count_nsmul, Multiset.count_nsmul] at hcount
    by_cases h1 : X₁ = 0
    · have h2 : X₂ = 0 := hempty.mp h1
      rw [h1, h2]
    · have h2 : X₂ ≠ 0 := fun hh => h1 (hempty.mpr hh)
      have hc1 : X₁.card ≠ 0 := fun hc => h1 (Multiset.card_eq_zero.mp hc)
      have hc2 : X₂.card ≠ 0 := fun hc => h2 (Multiset.card_eq_zero.mp hc)
      have hq1 : (X₁.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc1
      have hq2 : (X₂.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc2
      have hnat : X₁.count x * X₂.card = X₂.count x * X₁.card := by
        calc X₁.count x * X₂.card = X₂.card * X₁.count x := mul_comm _ _
          _ = X₁.card * X₂.count x := hcount
          _ = X₂.count x * X₁.card := mul_comm _ _
      have hq : (X₁.count x : ℚ) * (X₂.card : ℚ) =
          (X₂.count x : ℚ) * (X₁.card : ℚ) := by
        exact_mod_cast hnat
      exact (div_eq_div_iff hq1 hq2).mpr hq
  · intro hdiv
    have hempty : X₁ = 0 ↔ X₂ = 0 := by
      constructor
      · intro h1
        by_contra h2ne
        obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero h2ne
        have hle : 1 ≤ X₂.count y := Multiset.one_le_count_iff_mem.mpr hy
        have hpos : 0 < X₂.count y := by omega
        have hcpos : 0 < X₂.card := Multiset.card_pos.mpr h2ne
        have hqpos : (0 : ℚ) < (X₂.count y : ℚ) / (X₂.card : ℚ) :=
          div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hcpos)
        have hzero : (X₁.count y : ℚ) / (X₁.card : ℚ) = 0 := by
          rw [h1]
          simp
        rw [hdiv y] at hzero
        exact ne_of_gt hqpos hzero
      · intro h2
        by_contra h1ne
        obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero h1ne
        have hle : 1 ≤ X₁.count y := Multiset.one_le_count_iff_mem.mpr hy
        have hpos : 0 < X₁.count y := by omega
        have hcpos : 0 < X₁.card := Multiset.card_pos.mpr h1ne
        have hqpos : (0 : ℚ) < (X₁.count y : ℚ) / (X₁.card : ℚ) :=
          div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hcpos)
        have hzero : (X₂.count y : ℚ) / (X₂.card : ℚ) = 0 := by
          rw [h2]
          simp
        have heq := hdiv y
        rw [hzero] at heq
        exact ne_of_gt hqpos heq
    refine ⟨hempty, ?_⟩
    apply Multiset.ext'
    intro a
    rw [Multiset.count_nsmul, Multiset.count_nsmul]
    by_cases h1 : X₁ = 0
    · have h2 : X₂ = 0 := hempty.mp h1
      rw [h1, h2]
    · have h2 : X₂ ≠ 0 := fun hh => h1 (hempty.mpr hh)
      have hc1 : X₁.card ≠ 0 := fun hc => h1 (Multiset.card_eq_zero.mp hc)
      have hc2 : X₂.card ≠ 0 := fun hc => h2 (Multiset.card_eq_zero.mp hc)
      have hq1 : (X₁.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc1
      have hq2 : (X₂.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc2
      have hmul := (div_eq_div_iff hq1 hq2).mp (hdiv a)
      have hcast : ((X₁.count a * X₂.card : ℕ) : ℚ) =
          ((X₂.count a * X₁.card : ℕ) : ℚ) := by
        push_cast
        linarith
      have hnat : X₁.count a * X₂.card = X₂.count a * X₁.card :=
        Nat.cast_injective hcast
      calc X₂.card * X₁.count a = X₁.count a * X₂.card := mul_comm _ _
        _ = X₂.count a * X₁.card := hnat
        _ = X₁.card * X₂.count a := mul_comm _ _

/-- Scaling a multiset by a positive natural preserves its distribution. Hypothesis:
`0 < k`. -/
theorem sameDistribution_nsmul {X : Type*} (X₁ : Multiset X) {k : ℕ} (hk : 0 < k) :
    SameDistribution X₁ (k • X₁) := by
  constructor
  · constructor
    · intro h0
      rw [h0, smul_zero]
    · intro h0
      have hcard := congrArg Multiset.card h0
      rw [Multiset.card_nsmul, Multiset.card_zero] at hcard
      have hkne : k ≠ 0 := ne_of_gt hk
      have hzero : X₁.card = 0 := (Nat.mul_eq_zero.mp hcard).resolve_left hkne
      exact Multiset.card_eq_zero.mp hzero
  · rw [Multiset.card_nsmul, mul_comm k _, mul_smul]

/-- Two multisets have the same support when they contain the same elements, ignoring
multiplicities. Needs no hypotheses. -/
def SameSupport {X : Type*} (X₁ X₂ : Multiset X) : Prop :=
  ∀ x : X, x ∈ X₁ ↔ x ∈ X₂

/-- Same distribution implies same support. Hypothesis: `SameDistribution X₁ X₂`. -/
theorem SameDistribution.sameSupport {X : Type*} {X₁ X₂ : Multiset X}
    (h : SameDistribution X₁ X₂) :
    SameSupport X₁ X₂ := by
  obtain ⟨hempty, hcard⟩ := h
  intro x
  by_cases h1 : X₁ = 0
  · have h2 : X₂ = 0 := hempty.mp h1
    rw [h1, h2]
  · have h2 : X₂ ≠ 0 := fun hh => h1 (hempty.mpr hh)
    have hc1 : X₁.card ≠ 0 := fun hc => h1 (Multiset.card_eq_zero.mp hc)
    have hc2 : X₂.card ≠ 0 := fun hc => h2 (Multiset.card_eq_zero.mp hc)
    have e1 : x ∈ X₁ ↔ x ∈ X₂.card • X₁ :=
      (Multiset.mem_nsmul_of_ne_zero (a := x) (s := X₁) hc2).symm
    have e2 : x ∈ X₂ ↔ x ∈ X₁.card • X₂ :=
      (Multiset.mem_nsmul_of_ne_zero (a := x) (s := X₂) hc1).symm
    rw [e1, e2, hcard]

/-- Mean aggregation: the sum of mapped features scaled by the inverse multiset
cardinality over the reals. Requires `AddCommMonoid E` and `Module ℝ E`; no
nonemptiness hypothesis. On the empty multiset the value is zero, by the
inverse-of-zero convention (`(0 : ℝ)⁻¹ = 0`). -/
noncomputable def meanAgg {X E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : X → E) (M : Multiset X) : E :=
  ((M.card : ℝ)⁻¹) • (M.map f).sum

/-- Coordinatewise max aggregation: the supremum over members of each coordinate.
Defined for every encoder, multiset, and coordinate with no hypotheses. On the empty
multiset the value is zero by Lean's totalization convention, not an order-theoretic
least upper bound of the empty subset of reals. -/
noncomputable def vecMax {X ι : Type*} (f : X → ι → ℝ) (M : Multiset X) (i : ι) : ℝ :=
  sSup ((fun x => f x i) '' {x | x ∈ M})

/-- For a nonempty multiset, the coordinatewise max is the greatest value attained
at that coordinate. Hypothesis: `M ≠ 0`. -/
theorem vecMax_isGreatest {X ι : Type*} (f : X → ι → ℝ) {M : Multiset X}
    (hM : M ≠ 0) (i : ι) :
    IsGreatest ((fun x => f x i) '' {x | x ∈ M}) (vecMax f M i) := by
  unfold vecMax
  refine Set.Nonempty.isGreatest_csSup ?_ ?_
  · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hM
    exact ⟨f x i, x, hx, rfl⟩
  · apply Set.Finite.image
    clear hM
    induction M using Multiset.induction_on with
    | empty =>
      have heq : {x | x ∈ (0 : Multiset X)} = ∅ := by
        ext x
        simp
      rw [heq]
      exact Set.finite_empty
    | cons a s ih =>
      have heq : {x | x ∈ a ::ₘ s} = insert a {x | x ∈ s} := by
        ext x
        simp [Multiset.mem_cons]
      rw [heq]
      exact ih.insert a

/-- Coordinatewise rectified linear unit: the pointwise max of the coordinate and
zero. Defined for every vector and coordinate with no hypotheses. -/
noncomputable def vecRelu {ι : Type*} (v : ι → ℝ) (i : ι) : ℝ :=
  max (v i) 0

/-- ReLU-sum aggregation: apply the linear map, then coordinatewise ReLU, then sum.
Requires `AddCommMonoid E` and `Module ℝ E`. On the empty multiset the value is
zero, the sum of the empty multiset. -/
noncomputable def reluSumAgg {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : E →ₗ[ℝ] (ι → ℝ)) (M : Multiset E) : ι → ℝ :=
  (M.map (fun x => vecRelu (W x))).sum

/-- A message-passing layer with mean aggregation and an arbitrary idealized combine
function; no finite multilayer perceptron claim is made. Requires `AddCommMonoid E`
and `Module ℝ E`. -/
noncomputable def meanLayer {F E H : Type u} [AddCommMonoid E] [Module ℝ E]
    (f : F → E) (combine : F → E → H) : Layer F H where
  Message := E
  aggregate := meanAgg f
  combine := combine

/-- A message-passing layer with coordinatewise-max aggregation and an arbitrary
idealized combine function; no finite multilayer perceptron claim is made. Needs no
algebraic hypotheses. -/
noncomputable def maxLayer {F H ι : Type u}
    (f : F → ι → ℝ) (combine : F → (ι → ℝ) → H) : Layer F H where
  Message := ι → ℝ
  aggregate := vecMax f
  combine := combine

/-- A message-passing layer with ReLU-sum aggregation and an arbitrary idealized
combine function; no finite multilayer perceptron claim is made. Requires
`AddCommMonoid E` and `Module ℝ E`. -/
noncomputable def reluSumLayer {E H ι : Type u} [AddCommMonoid E] [Module ℝ E]
    (W : E →ₗ[ℝ] (ι → ℝ)) (combine : E → (ι → ℝ) → H) : Layer E H where
  Message := ι → ℝ
  aggregate := reluSumAgg W
  combine := combine

private theorem vecRelu_smul_of_nonneg {ι : Type*} (v : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) : vecRelu (c • v) = c • vecRelu v := by
  funext i
  simp only [vecRelu, Pi.smul_apply, smul_eq_mul]
  by_cases ha : 0 ≤ v i
  · rw [max_eq_left ha]
    have hmul : 0 ≤ c * (v i) := mul_nonneg hc ha
    rw [max_eq_left hmul]
  · have hlt : v i < 0 := lt_of_not_ge ha
    have hle : v i ≤ 0 := le_of_lt hlt
    rw [max_eq_right hle]
    have hmul : c * (v i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hle
    rw [max_eq_right hmul, mul_zero]

private theorem exists_nonneg_smul_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u : E) (M : Multiset E)
    (hM : ∀ x ∈ M, ∃ c : ℝ, 0 ≤ c ∧ x = c • u) :
    ∃ C : ℝ, 0 ≤ C ∧ M.sum = C • u := by
  induction M using Multiset.induction_on with
  | empty =>
    exact ⟨0, le_refl 0, by simp⟩
  | cons y s ih =>
    obtain ⟨c1, hc1, hy⟩ := hM y (Multiset.mem_cons_self y s)
    have hs : ∀ x ∈ s, ∃ c : ℝ, 0 ≤ c ∧ x = c • u := by
      intro x hx
      exact hM x (Multiset.mem_cons_of_mem hx)
    obtain ⟨c2, hc2, hs_eq⟩ := ih hs
    exact ⟨c1 + c2, add_nonneg hc1 hc2, by
      rw [Multiset.sum_cons, hy, hs_eq, ← add_smul]⟩

/-- ReLU-sum aggregation commutes with the multiset sum when every member is a
nonnegative scalar multiple of one vector. Requires `AddCommMonoid E` and
`Module ℝ E`. Hypothesis: every `x ∈ M` equals `c • u` for some `0 ≤ c`. -/
theorem reluSumAgg_eq_vecRelu_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : E →ₗ[ℝ] (ι → ℝ)) (u : E) (M : Multiset E)
    (hM : ∀ x ∈ M, ∃ c : ℝ, 0 ≤ c ∧ x = c • u) :
    reluSumAgg W M = vecRelu (W M.sum) := by
  induction M using Multiset.induction_on with
  | empty =>
    unfold reluSumAgg vecRelu
    simp only [Multiset.map_zero, Multiset.sum_zero, map_zero, Pi.zero_apply,
      max_self]
    funext i
    simp
  | cons y s ih =>
    obtain ⟨c1, hc1, hy⟩ := hM y (Multiset.mem_cons_self y s)
    have hs : ∀ x ∈ s, ∃ c : ℝ, 0 ≤ c ∧ x = c • u := by
      intro x hx
      exact hM x (Multiset.mem_cons_of_mem hx)
    have ih_eq := ih hs
    obtain ⟨c2, hc2, hs_sum⟩ := exists_nonneg_smul_sum u s hs
    have hWy : W y = c1 • W u := by rw [hy, map_smul]
    have hWs : W s.sum = c2 • W u := by rw [hs_sum, map_smul]
    have hsum_eq : (y ::ₘ s).sum = (c1 + c2) • u := by
      rw [Multiset.sum_cons, hy, hs_sum, ← add_smul]
    have hWsum : W (y ::ₘ s).sum = (c1 + c2) • W u := by
      rw [hsum_eq, map_smul]
    have hvec1 := vecRelu_smul_of_nonneg (W u) hc1
    have hvec2 := vecRelu_smul_of_nonneg (W u) hc2
    have hvec12 := vecRelu_smul_of_nonneg (W u) (add_nonneg hc1 hc2)
    unfold reluSumAgg at ih_eq ⊢
    rw [Multiset.map_cons, Multiset.sum_cons, ih_eq, hWy, hWs, hWsum]
    rw [hvec1, hvec2, hvec12, ← add_smul]

/-- For every finite input dimension `d`, zero included, one pair of distinct
multisets of coordinatewise strictly positive vectors is confused by every finite
output width `n`, zero included, and every bias-free real linear map from real
`d`-vectors to real `n`-vectors, followed by coordinatewise ReLU and sum. The
dimension `d` is a parameter and there are no hypotheses; the pair, its
distinctness, the strict positivity in every coordinate, and the confusion by
every width and map are all part of the conclusion. -/
theorem exists_ne_multisets_reluSumAgg_eq (d : ℕ) :
    ∃ X₁ X₂ : Multiset (Fin d → ℝ),
      X₁ ≠ X₂ ∧
      (∀ x ∈ X₁, ∀ j : Fin d, 0 < x j) ∧
      (∀ x ∈ X₂, ∀ j : Fin d, 0 < x j) ∧
      ∀ (n : ℕ) (W : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
        reluSumAgg W X₁ = reluSumAgg W X₂ := by
  let u : Fin d → ℝ := fun _ => 1
  let X₁ : Multiset (Fin d → ℝ) := u ::ₘ {u}
  let X₂ : Multiset (Fin d → ℝ) := {((2 : ℝ) • u)}
  refine ⟨X₁, X₂, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hcard := congrArg Multiset.card heq
    simp [X₁, X₂] at hcard
  · intro x hx j
    simp only [X₁, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hx
    rcases hx with rfl
    show (0 : ℝ) < u j
    simp [u]
  · intro x hx j
    simp only [X₂, Multiset.mem_singleton] at hx
    rw [hx]
    show (0 : ℝ) < (((2 : ℝ) • u) j)
    rw [Pi.smul_apply, smul_eq_mul]
    simp [u]
  · intro n W
    have h1mem : ∀ x ∈ X₁, ∃ c : ℝ, 0 ≤ c ∧ x = c • u := by
      intro x hx
      simp only [X₁, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hx
      rcases hx with rfl
      exact ⟨1, zero_le_one, (one_smul ℝ u).symm⟩
    have h2mem : ∀ x ∈ X₂, ∃ c : ℝ, 0 ≤ c ∧ x = c • u := by
      intro x hx
      simp only [X₂, Multiset.mem_singleton] at hx
      rw [hx]
      exact ⟨2, zero_le_two, rfl⟩
    have h1 := reluSumAgg_eq_vecRelu_sum W u X₁ h1mem
    have h2 := reluSumAgg_eq_vecRelu_sum W u X₂ h2mem
    have hsum1 : X₁.sum = u + u := by simp [X₁]
    have hsum2 : X₂.sum = (2 : ℝ) • u := by simp [X₂]
    have hsum_eq : X₁.sum = X₂.sum := by
      rw [hsum1, hsum2, two_smul]
    rw [h1, h2, hsum_eq]

private def reluG6 : SimpleGraph (Fin 6) where
  Adj v w :=
    (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) ∨ (v = 0 ∧ w = 2) ∨ (v = 2 ∧ w = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private def reluH6 : SimpleGraph (Fin 6) where
  Adj v w := (v = 0 ∧ w = 3) ∨ (v = 3 ∧ w = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel reluG6.Adj := fun v w => by
  change Decidable ((v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) ∨ (v = 0 ∧ w = 2) ∨
    (v = 2 ∧ w = 0))
  infer_instance

private instance : DecidableRel reluH6.Adj := fun v w => by
  change Decidable ((v = 0 ∧ w = 3) ∨ (v = 3 ∧ w = 0))
  infer_instance

/-- For every finite input dimension `d`, zero included, the same pair of 6-vertex
graphs with fixed raw initial feature maps, 1-WL-distinguished at round 1, receives
equal embeddings at depth 1 for every finite output width `n`, zero included, every
bias-free real linear map, every idealized combine, every tail, and every readout.
The theorem takes the dimension `d` and no hypotheses; the graph pair, the initial
maps, the round-1 WL distinguishing, and the universal width, map, combine, tail,
and readout are all part of the conclusion. Raw inputs and aggregated messages are
finite real vectors, but the hidden feature `H₁` may be any type in universe zero
(`Bool` specializes); the readout codomain is arbitrary and there is no pre-encoder
in this depth-one result. -/
theorem exists_wlDistinguishesAt_reluSumLayer_graphEmbedding_eq (d : ℕ) :
    ∃ (G H : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (initialG initialH : Fin 6 → Fin d → ℝ),
      wlDistinguishesAt G H initialG initialH 1 ∧
      ∀ (n : ℕ) (W : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ))
        {H₁ : Type} (combine : (Fin d → ℝ) → (Fin n → ℝ) → H₁)
        (tail : ℕ → Layer H₁ H₁) {O : Type*} (readout : Multiset H₁ → O),
        let F : ℕ → Type := fun k => match k with | 0 => Fin d → ℝ | _ + 1 => H₁
        let layers : (k : ℕ) → Layer (F k) (F (k + 1)) := fun k =>
          match k with | 0 => reluSumLayer W combine | k + 1 => tail k
        graphEmbedding G layers initialG 1 readout =
          graphEmbedding H layers initialH 1 readout := by
  let u : Fin d → ℝ := fun _ => 1
  let t : Fin d → ℝ := (2 : ℝ) • u
  let c : Fin d → ℝ := 0
  let init : Fin 6 → Fin d → ℝ := fun v =>
    if v = 0 then c else if v = 1 then u else if v = 2 then u
    else if v = 3 then t else c
  refine ⟨reluG6, reluH6, inferInstance, inferInstance, init, init, ?_, ?_⟩
  · have hdeg : Finset.univ.val.map (fun v : Fin 6 =>
        (reluG6.neighborFinset v).card) ≠ Finset.univ.val.map
        (fun v : Fin 6 => (reluH6.neighborFinset v).card) := by
      decide
    intro heq
    have hmap := congrArg (Multiset.map fun c : WLColor (Fin d → ℝ) 1 =>
      c.2.card) heq
    have eG : Multiset.map (fun c : WLColor (Fin d → ℝ) 1 => c.2.card)
        (wlColors reluG6 init 1) =
        Finset.univ.val.map fun v : Fin 6 =>
          (reluG6.neighborFinset v).card := by
      simp only [wlColors, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro v _
      simp only [Function.comp_apply, wlColor, nodeFeatures, Layer.step,
        neighborFeatures, id_eq, WLColor]
      simp only [Multiset.card_map]
      rfl
    have eH : Multiset.map (fun c : WLColor (Fin d → ℝ) 1 => c.2.card)
        (wlColors reluH6 init 1) =
        Finset.univ.val.map fun v : Fin 6 =>
          (reluH6.neighborFinset v).card := by
      simp only [wlColors, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro v _
      simp only [Function.comp_apply, wlColor, nodeFeatures, Layer.step,
        neighborFeatures, id_eq, WLColor]
      simp only [Multiset.card_map]
      rfl
    rw [eG, eH] at hmap
    exact hdeg hmap
  · intro n W _ combine tail _ readout F layers
    have hi0 : init 0 = c := by
      simp [init]
    have hi1 : init 1 = u := by
      simp [init, show (1 : Fin 6) ≠ 0 by decide]
    have hi2 : init 2 = u := by
      simp [init, show (2 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 1 by decide]
    have hi3 : init 3 = t := by
      simp [init, show (3 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 1 by decide,
        show (3 : Fin 6) ≠ 2 by decide]
    have hnG0 : reluG6.neighborFinset 0 = {1, 2} := by decide
    have hnG1 : reluG6.neighborFinset 1 = {0} := by decide
    have hnG2 : reluG6.neighborFinset 2 = {0} := by decide
    have hnG3 : reluG6.neighborFinset 3 = ∅ := by decide
    have hnG4 : reluG6.neighborFinset 4 = ∅ := by decide
    have hnG5 : reluG6.neighborFinset 5 = ∅ := by decide
    have hnH0 : reluH6.neighborFinset 0 = {3} := by decide
    have hnH1 : reluH6.neighborFinset 1 = ∅ := by decide
    have hnH2 : reluH6.neighborFinset 2 = ∅ := by decide
    have hnH3 : reluH6.neighborFinset 3 = {0} := by decide
    have hnH4 : reluH6.neighborFinset 4 = ∅ := by decide
    have hnH5 : reluH6.neighborFinset 5 = ∅ := by decide
    have hni : (1 : Fin 6) ∉ ({2} : Finset (Fin 6)) := by decide
    have hG0 : neighborFeatures reluG6 init 0 = u ::ₘ {u} := by
      simp only [neighborFeatures, hnG0, Finset.insert_val_of_notMem hni,
        Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton, hi1, hi2]
    have hG1 : neighborFeatures reluG6 init 1 = {c} := by
      simp only [neighborFeatures, hnG1, Finset.singleton_val,
        Multiset.map_singleton, hi0]
    have hG2 : neighborFeatures reluG6 init 2 = {c} := by
      simp only [neighborFeatures, hnG2, Finset.singleton_val,
        Multiset.map_singleton, hi0]
    have hG3 : neighborFeatures reluG6 init 3 = 0 := by
      simp only [neighborFeatures, hnG3, Finset.empty_val, Multiset.map_zero]
    have hG4 : neighborFeatures reluG6 init 4 = 0 := by
      simp only [neighborFeatures, hnG4, Finset.empty_val, Multiset.map_zero]
    have hG5 : neighborFeatures reluG6 init 5 = 0 := by
      simp only [neighborFeatures, hnG5, Finset.empty_val, Multiset.map_zero]
    have hH0 : neighborFeatures reluH6 init 0 = {t} := by
      simp only [neighborFeatures, hnH0, Finset.singleton_val,
        Multiset.map_singleton, hi3]
    have hH1 : neighborFeatures reluH6 init 1 = 0 := by
      simp only [neighborFeatures, hnH1, Finset.empty_val, Multiset.map_zero]
    have hH2 : neighborFeatures reluH6 init 2 = 0 := by
      simp only [neighborFeatures, hnH2, Finset.empty_val, Multiset.map_zero]
    have hH3 : neighborFeatures reluH6 init 3 = {c} := by
      simp only [neighborFeatures, hnH3, Finset.singleton_val,
        Multiset.map_singleton, hi0]
    have hH4 : neighborFeatures reluH6 init 4 = 0 := by
      simp only [neighborFeatures, hnH4, Finset.empty_val, Multiset.map_zero]
    have hH5 : neighborFeatures reluH6 init 5 = 0 := by
      simp only [neighborFeatures, hnH5, Finset.empty_val, Multiset.map_zero]
    have hempty : reluSumAgg W (0 : Multiset (Fin d → ℝ)) = 0 := by
      simp only [reluSumAgg, Multiset.map_zero, Multiset.sum_zero]
    have hcmem : ∀ x ∈ ({c} : Multiset (Fin d → ℝ)),
        ∃ c' : ℝ, 0 ≤ c' ∧ x = c' • u := by
      intro x hx
      simp only [Multiset.mem_singleton] at hx
      rw [hx]
      exact ⟨0, le_refl 0, by simp [c]⟩
    have hcsum : ({c} : Multiset (Fin d → ℝ)).sum = 0 := by simp [c]
    have hcsingle : reluSumAgg W {c} = 0 := by
      have h1 := reluSumAgg_eq_vecRelu_sum W u _ hcmem
      rw [h1, hcsum, map_zero]
      funext i
      simp only [vecRelu, Pi.zero_apply, max_self]
    have h1mem : ∀ x ∈ (u ::ₘ {u} : Multiset (Fin d → ℝ)),
        ∃ c : ℝ, 0 ≤ c ∧ x = c • u := by
      intro x hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton, or_self] at hx
      rcases hx with rfl
      exact ⟨1, zero_le_one, (one_smul ℝ u).symm⟩
    have h2mem : ∀ x ∈ ({t} : Multiset (Fin d → ℝ)),
        ∃ c : ℝ, 0 ≤ c ∧ x = c • u := by
      intro x hx
      simp only [Multiset.mem_singleton] at hx
      rw [hx]
      exact ⟨2, zero_le_two, rfl⟩
    have hzero : reluSumAgg W (u ::ₘ {u}) = reluSumAgg W {t} := by
      have ha1 := reluSumAgg_eq_vecRelu_sum W u _ h1mem
      have ha2 := reluSumAgg_eq_vecRelu_sum W u _ h2mem
      have hsum1 : (u ::ₘ {u} : Multiset (Fin d → ℝ)).sum = u + u := by simp
      have hsum2 : ({t} : Multiset (Fin d → ℝ)).sum = (2 : ℝ) • u := by simp [t]
      have hsum_eq : (u ::ₘ {u} : Multiset (Fin d → ℝ)).sum =
          ({t} : Multiset (Fin d → ℝ)).sum := by
        rw [hsum1, hsum2, two_smul]
      rw [ha1, ha2, hsum_eq]
    simp only [graphEmbedding]
    apply congrArg
    apply Multiset.map_congr rfl
    intro v _
    fin_cases v
    · change nodeFeatures reluG6 layers init 1 0 =
          nodeFeatures reluH6 layers init 1 0
      simp only [nodeFeatures, Layer.step, layers, reluSumLayer]
      rw [hG0, hH0, hzero]
    · change nodeFeatures reluG6 layers init 1 1 =
          nodeFeatures reluH6 layers init 1 1
      simp only [nodeFeatures, Layer.step, layers, reluSumLayer]
      rw [hG1, hH1, hcsingle, hempty]
    · change nodeFeatures reluG6 layers init 1 2 =
          nodeFeatures reluH6 layers init 1 2
      simp only [nodeFeatures, Layer.step, layers, reluSumLayer]
      rw [hG2, hH2, hcsingle, hempty]
    · change nodeFeatures reluG6 layers init 1 3 =
          nodeFeatures reluH6 layers init 1 3
      simp only [nodeFeatures, Layer.step, layers, reluSumLayer]
      rw [hG3, hH3, hempty, hcsingle]
    · change nodeFeatures reluG6 layers init 1 4 =
          nodeFeatures reluH6 layers init 1 4
      simp only [nodeFeatures, Layer.step, layers, reluSumLayer]
      rw [hG4, hH4]
    · change nodeFeatures reluG6 layers init 1 5 =
          nodeFeatures reluH6 layers init 1 5
      simp only [nodeFeatures, Layer.step, layers, reluSumLayer]
      rw [hG5, hH5]

/-- Mean aggregation agrees on multisets with the same distribution. Hypotheses:
`AddCommMonoid E`, `Module ℝ E`, and `SameDistribution X₁ X₂`. -/
theorem meanAgg_eq_of_sameDistribution {X E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : X → E) {X₁ X₂ : Multiset X} (h : SameDistribution X₁ X₂) :
    meanAgg f X₁ = meanAgg f X₂ := by
  unfold meanAgg
  obtain ⟨hempty, hcard⟩ := h
  by_cases h1 : X₁ = 0
  · have h2 : X₂ = 0 := hempty.mp h1
    rw [h1, h2]
  · have h2 : X₂ ≠ 0 := fun hh => h1 (hempty.mpr hh)
    have hc1 : X₁.card ≠ 0 := fun hc => h1 (Multiset.card_eq_zero.mp hc)
    have hc2 : X₂.card ≠ 0 := fun hc => h2 (Multiset.card_eq_zero.mp hc)
    have ha : (X₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc1
    have hb : (X₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc2
    have hmap := congrArg (Multiset.map f) hcard
    rw [Multiset.map_nsmul, Multiset.map_nsmul] at hmap
    have hsum := congrArg Multiset.sum hmap
    have e1 : ((X₂.card • (X₁.map f)).sum) = X₂.card • ((X₁.map f).sum) :=
      Multiset.sumAddMonoidHom.map_nsmul _ _
    have e2 : ((X₁.card • (X₂.map f)).sum) = X₁.card • ((X₂.map f).sum) :=
      Multiset.sumAddMonoidHom.map_nsmul _ _
    rw [e1, e2] at hsum
    have hrs : ((X₂.card : ℝ)) • ((X₁.map f).sum) =
        ((X₁.card : ℝ)) • ((X₂.map f).sum) := by
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      exact hsum
    have hboth := congrArg
      (fun x => ((X₁.card : ℝ)⁻¹ * (X₂.card : ℝ)⁻¹) • x) hrs
    have hl : ((X₁.card : ℝ)⁻¹ * (X₂.card : ℝ)⁻¹) •
        (((X₂.card : ℝ)) • ((X₁.map f).sum)) =
        ((X₁.card : ℝ)⁻¹) • ((X₁.map f).sum) := by
      rw [← mul_smul, mul_assoc, inv_mul_cancel₀ hb, mul_one]
    have hr : ((X₁.card : ℝ)⁻¹ * (X₂.card : ℝ)⁻¹) •
        (((X₁.card : ℝ)) • ((X₂.map f).sum)) =
        ((X₂.card : ℝ)⁻¹) • ((X₂.map f).sum) := by
      rw [mul_comm ((X₁.card : ℝ)⁻¹) _, ← mul_smul, mul_assoc,
        inv_mul_cancel₀ ha, mul_one]
    rw [hl, hr] at hboth
    exact hboth

private theorem prod_map_prime_pos {X : Type*} (g : X → ℕ)
    (hg : ∀ x, Nat.Prime (g x)) (M : Multiset X) :
    0 < (M.map g).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_pos (hg y).pos ih

private theorem sum_log_eq_log_prod {X : Type*} (g : X → ℕ)
    (hg : ∀ x, Nat.Prime (g x)) (M : Multiset X) :
    ((M.map (fun x => Real.log (g x : ℝ))).sum) =
      Real.log (((M.map g).prod : ℕ) : ℝ) := by
  induction M using Multiset.induction_on with
  | empty => simp [Real.log_one]
  | cons y s ih =>
    have h1 : (g y : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hg y).pos)
    have h2 : (((s.map g).prod : ℕ) : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (prod_map_prime_pos g hg s))
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons,
      Multiset.prod_cons, Nat.cast_mul, Real.log_mul h1 h2, ih]

private theorem factorization_prod_map_eq_count {X : Type*} [DecidableEq X]
    (g : X → ℕ) (hg : ∀ x, Nat.Prime (g x))
    (hinj : Function.Injective g) (M : Multiset X) (x : X) :
    ((M.map g).prod).factorization (g x) = M.count x := by
  induction M using Multiset.induction_on with
  | empty => simp [Nat.factorization_one]
  | cons y s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      Nat.factorization_mul (hg y).ne_zero
        (ne_of_gt (prod_map_prime_pos g hg s))]
    rw [Finsupp.add_apply, (hg y).factorization]
    by_cases h : y = x
    · subst h
      rw [Finsupp.single_apply, ite_eq_left rfl, Multiset.count_cons_self, ih,
        add_comm]
    · rw [Finsupp.single_apply,
        ite_eq_right (fun hcontra => h (hinj hcontra)),
        Multiset.count_cons_of_ne (Ne.symm h), ih, zero_add]

private theorem meanAgg_log_pos {X : Type*} (g : X → ℕ)
    (hg : ∀ x, Nat.Prime (g x)) (M : Multiset X) (hne : M ≠ 0) :
    0 < meanAgg (fun x => Real.log (g x : ℝ)) M := by
  obtain ⟨a, ha_mem⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha_mem
  unfold meanAgg
  rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, smul_eq_mul]
  have ha : 0 < Real.log (g a : ℝ) :=
    Real.log_pos (by exact_mod_cast (hg a).one_lt)
  have hnonneg : 0 ≤ ((s.map (fun x => Real.log (g x : ℝ)))).sum := by
    apply Multiset.sum_nonneg
    intro y hy
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hy
    exact le_of_lt (Real.log_pos (by exact_mod_cast (hg x).one_lt))
  have hcard : (0 : ℝ) < ((s.card + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < s.card + 1)
  have hsum : 0 < Real.log (g a : ℝ) +
      ((s.map (fun x => Real.log (g x : ℝ)))).sum := by linarith
  exact mul_pos (inv_pos.mpr hcard) hsum

private theorem sum_map_eval_coord {X : Type*} (n : ℕ) (i₀ : Fin n)
    (f : X → ℝ) (M : Multiset X) :
    ((M.map (fun x i => if i = i₀ then f x else 0)).sum) i₀ =
      (M.map f).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons,
      Multiset.sum_cons, Pi.add_apply]
    change (if i₀ = i₀ then f y else 0) +
        ((s.map (fun x i => if i = i₀ then f x else 0)).sum) i₀ =
        f y + (s.map f).sum
    rw [ite_eq_left rfl, ih]

/-- Over a countable type, some real-valued encoder makes mean aggregation agree
exactly on same-distribution pairs. Hypothesis: `Countable X`; no claim about which
encoder or its regularity. -/
theorem exists_meanAgg_eq_iff_sameDistribution {X : Type u} [Countable X] :
    ∃ f : X → ℝ, ∀ X₁ X₂ : Multiset X,
      meanAgg f X₁ = meanAgg f X₂ ↔ SameDistribution X₁ X₂ := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat X
  let g : X → ℕ := fun x => Nat.nth Nat.Prime (e x)
  have hg : ∀ x, Nat.Prime (g x) := fun x => Nat.prime_nth_prime (e x)
  have hinj : Function.Injective g := by
    intro a b hab
    have hmono : StrictMono (Nat.nth Nat.Prime) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hab' : Nat.nth Nat.Prime (e a) = Nat.nth Nat.Prime (e b) := hab
    exact he (hmono.injective hab')
  refine ⟨fun x => Real.log (g x : ℝ), fun X₁ X₂ => ⟨?_, fun h =>
    meanAgg_eq_of_sameDistribution _ h⟩⟩
  intro hmean
  have hempty0 : ∀ (f : X → ℝ), meanAgg f 0 = 0 := fun f => by simp [meanAgg]
  have hempty : X₁ = 0 ↔ X₂ = 0 := by
    constructor
    · intro h1
      by_contra h2ne
      have hpos := meanAgg_log_pos g hg X₂ h2ne
      rw [h1, hempty0] at hmean
      linarith
    · intro h2
      by_contra h1ne
      have hpos := meanAgg_log_pos g hg X₁ h1ne
      rw [h2, hempty0] at hmean
      linarith
  refine ⟨hempty, ?_⟩
  by_cases h1 : X₁ = 0
  · have h2 : X₂ = 0 := hempty.mp h1
    rw [h1, h2]
  · have h2 : X₂ ≠ 0 := fun hh => h1 (hempty.mpr hh)
    have hc1 : X₁.card ≠ 0 := fun hc => h1 (Multiset.card_eq_zero.mp hc)
    have hc2 : X₂.card ≠ 0 := fun hc => h2 (Multiset.card_eq_zero.mp hc)
    have ha : (X₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc1
    have hb : (X₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc2
    simp only [meanAgg, smul_eq_mul] at hmean
    have hS1 : ((X₁.map (fun x => Real.log (g x : ℝ))).sum) =
        Real.log (((X₁.map g).prod : ℕ) : ℝ) := sum_log_eq_log_prod g hg X₁
    have hS2 : ((X₂.map (fun x => Real.log (g x : ℝ))).sum) =
        Real.log (((X₂.map g).prod : ℕ) : ℝ) := sum_log_eq_log_prod g hg X₂
    have key : (X₂.card : ℝ) *
          ((X₁.map (fun x => Real.log (g x : ℝ))).sum) =
        (X₁.card : ℝ) * ((X₂.map (fun x => Real.log (g x : ℝ))).sum) := by
      have h2 := congrArg
        (fun t : ℝ => (X₁.card : ℝ) * ((X₂.card : ℝ) * t)) hmean
      have e1 : (X₁.card : ℝ) * ((X₂.card : ℝ) *
            (((X₁.card : ℝ))⁻¹ *
              ((X₁.map (fun x => Real.log (g x : ℝ))).sum))) =
          (X₂.card : ℝ) * ((X₁.map (fun x => Real.log (g x : ℝ))).sum) := by
        have hcan : (X₁.card : ℝ) * (((X₁.card : ℝ))⁻¹ *
            ((X₁.map (fun x => Real.log (g x : ℝ))).sum)) =
            ((X₁.map (fun x => Real.log (g x : ℝ))).sum) := by
          rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
        calc (X₁.card : ℝ) * ((X₂.card : ℝ) * (((X₁.card : ℝ))⁻¹ *
              ((X₁.map (fun x => Real.log (g x : ℝ))).sum)))
            = (X₂.card : ℝ) * ((X₁.card : ℝ) * (((X₁.card : ℝ))⁻¹ *
              ((X₁.map (fun x => Real.log (g x : ℝ))).sum))) := by ring
          _ = (X₂.card : ℝ) *
              ((X₁.map (fun x => Real.log (g x : ℝ))).sum) := by rw [hcan]
      have e2 : (X₁.card : ℝ) * ((X₂.card : ℝ) *
            (((X₂.card : ℝ))⁻¹ *
              ((X₂.map (fun x => Real.log (g x : ℝ))).sum))) =
          (X₁.card : ℝ) * ((X₂.map (fun x => Real.log (g x : ℝ))).sum) := by
        have hcan : (X₂.card : ℝ) * (((X₂.card : ℝ))⁻¹ *
            ((X₂.map (fun x => Real.log (g x : ℝ))).sum)) =
            ((X₂.map (fun x => Real.log (g x : ℝ))).sum) := by
          rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
        calc (X₁.card : ℝ) * ((X₂.card : ℝ) * (((X₂.card : ℝ))⁻¹ *
              ((X₂.map (fun x => Real.log (g x : ℝ))).sum)))
            = ((X₂.card : ℝ) * (((X₂.card : ℝ))⁻¹ *
              ((X₂.map (fun x => Real.log (g x : ℝ))).sum))) *
              (X₁.card : ℝ) := by ring
          _ = ((X₂.map (fun x => Real.log (g x : ℝ))).sum) *
              (X₁.card : ℝ) := by rw [hcan]
          _ = (X₁.card : ℝ) *
              ((X₂.map (fun x => Real.log (g x : ℝ))).sum) := by ring
      rw [e1, e2] at h2
      exact h2
    rw [hS1, hS2] at key
    have hlog : Real.log (((X₁.map g).prod ^ X₂.card : ℕ) : ℝ) =
        Real.log (((X₂.map g).prod ^ X₁.card : ℕ) : ℝ) := by
      simp only [Nat.cast_pow, Real.log_pow]
      exact key
    have hP1 : 0 < (((X₁.map g).prod : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (prod_map_prime_pos g hg X₁)
    have hP2 : 0 < (((X₂.map g).prod : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (prod_map_prime_pos g hg X₂)
    have hA : ((((X₁.map g).prod ^ X₂.card : ℕ)) : ℝ) ∈ Set.Ioi (0 : ℝ) := by
      rw [Set.mem_Ioi, Nat.cast_pow]
      exact pow_pos hP1 _
    have hB : ((((X₂.map g).prod ^ X₁.card : ℕ)) : ℝ) ∈ Set.Ioi (0 : ℝ) := by
      rw [Set.mem_Ioi, Nat.cast_pow]
      exact pow_pos hP2 _
    have hnat : (X₁.map g).prod ^ X₂.card = (X₂.map g).prod ^ X₁.card :=
      Nat.cast_injective (Real.log_injOn_pos hA hB hlog)
    apply Multiset.ext'
    intro x
    have hfact := congrArg
      (fun N : ℕ => N.factorization (g x)) hnat
    simp only [Nat.factorization_pow, Finsupp.nsmul_apply, nsmul_eq_mul] at hfact
    rw [factorization_prod_map_eq_count g hg hinj X₁ x,
      factorization_prod_map_eq_count g hg hinj X₂ x] at hfact
    rw [Multiset.count_nsmul, Multiset.count_nsmul]
    exact hfact

/-- Over a countable type, in any positive dimension, some vector-valued encoder
makes mean aggregation agree exactly on same-distribution pairs. Hypotheses:
`Countable X` and `NeZero n`. -/
theorem exists_vec_meanAgg_eq_iff_sameDistribution {X : Type u} [Countable X]
    (n : ℕ) [NeZero n] :
    ∃ f : X → Fin n → ℝ, ∀ X₁ X₂ : Multiset X,
      meanAgg f X₁ = meanAgg f X₂ ↔ SameDistribution X₁ X₂ := by
  obtain ⟨f, hf⟩ := exists_meanAgg_eq_iff_sameDistribution (X := X)
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  refine ⟨fun x i => if i = i₀ then f x else 0, fun X₁ X₂ => ⟨?_, fun h =>
    meanAgg_eq_of_sameDistribution _ h⟩⟩
  intro hmean
  have hcoord : ∀ M : Multiset X,
      meanAgg (fun x i => if i = i₀ then f x else 0) M i₀ =
        meanAgg f M := by
    intro M
    unfold meanAgg
    rw [Pi.smul_apply, sum_map_eval_coord n i₀ f M]
  have hfun := congrFun hmean i₀
  rw [hcoord, hcoord] at hfun
  exact (hf X₁ X₂).mp hfun

/-- A layer is distribution invariant when its aggregator agrees on all
same-distribution pairs. Needs no hypotheses beyond the layer. -/
def IsDistributionInvariant {F H : Type u} (layer : Layer F H) : Prop :=
  ∀ X₁ X₂ : Multiset F, SameDistribution X₁ X₂ → layer.aggregate X₁ = layer.aggregate X₂

/-- Every mean layer is distribution invariant. Hypotheses: `AddCommMonoid E` and
`Module ℝ E`. -/
theorem isDistributionInvariant_meanLayer {F E H : Type u} [AddCommMonoid E] [Module ℝ E]
    (f : F → E) (combine : F → E → H) :
    IsDistributionInvariant (meanLayer f combine) := by
  intro X₁ X₂ h
  exact meanAgg_eq_of_sameDistribution f h

/-- A common distribution-equitable pair of colorings equates the whole vertex-color
multisets of the two graphs unconditionally, and compares vertices conditionally:
for each vertex of `G` and vertex of `H` with equal coloring values, their initial
colors agree and their multisets of neighbor colors have the same distribution. No
such pairwise assertion is made for vertices of unequal colors. Needs finite vertex
types (`Fintype V`, `Fintype W`) and decidable adjacency (`DecidableRel G.Adj`,
`DecidableRel H.Adj`). -/
def IsCommonDistributionEquitable {C : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (initialG : V → C) (initialH : W → C) {α : Type*} (cG : V → α) (cH : W → α) : Prop :=
  Finset.univ.val.map cG = Finset.univ.val.map cH ∧
    (∀ (v : V) (w : W), cG v = cH w → initialG v = initialH w) ∧
    (∀ (v : V) (w : W), cG v = cH w →
      SameDistribution (neighborFeatures G cG v) (neighborFeatures H cH w))

private theorem multiset_nsmul_injective {X : Type*} {n : ℕ}
    (hn : n ≠ 0) {M₁ M₂ : Multiset X} (h : n • M₁ = n • M₂) : M₁ = M₂ := by
  classical
  apply Multiset.ext'
  intro a
  have hcount := congrArg (Multiset.count a) h
  rw [Multiset.count_nsmul, Multiset.count_nsmul] at hcount
  exact mul_left_cancel₀ hn hcount

private theorem SameDistribution_symm {X : Type*} {X₁ X₂ : Multiset X}
    (h : SameDistribution X₁ X₂) : SameDistribution X₂ X₁ :=
  ⟨h.1.symm, h.2.symm⟩

private theorem SameDistribution_trans {X : Type*} {X₁ X₂ X₃ : Multiset X}
    (h12 : SameDistribution X₁ X₂) (h23 : SameDistribution X₂ X₃) :
    SameDistribution X₁ X₃ := by
  obtain ⟨hempty12, hcard12⟩ := h12
  obtain ⟨hempty23, hcard23⟩ := h23
  refine ⟨hempty12.trans hempty23, ?_⟩
  by_cases h2 : X₂ = 0
  · have h1 : X₁ = 0 := hempty12.mpr h2
    have h3 : X₃ = 0 := hempty23.mp h2
    rw [h1, h3, smul_zero]
  · have hc2 : X₂.card ≠ 0 := fun hc => h2 (Multiset.card_eq_zero.mp hc)
    have h12' := congrArg (fun M => X₃.card • M) hcard12
    have h23' := congrArg (fun M => X₁.card • M) hcard23
    rw [← mul_smul, ← mul_smul] at h12'
    rw [← mul_smul, ← mul_smul] at h23'
    have hcomm : X₃.card * X₁.card = X₁.card * X₃.card := mul_comm _ _
    rw [hcomm] at h12'
    have hchain : (X₃.card * X₂.card) • X₁ = (X₁.card * X₂.card) • X₃ :=
      h12'.trans h23'
    have hcomm1 : X₃.card * X₂.card = X₂.card * X₃.card := mul_comm _ _
    have hcomm2 : X₁.card * X₂.card = X₂.card * X₁.card := mul_comm _ _
    rw [hcomm1, hcomm2, mul_smul, mul_smul] at hchain
    exact multiset_nsmul_injective hc2 hchain

private theorem SameSupport_symm {X : Type*} {X₁ X₂ : Multiset X}
    (h : SameSupport X₁ X₂) : SameSupport X₂ X₁ :=
  fun x => (h x).symm

private theorem SameSupport_trans {X : Type*} {X₁ X₂ X₃ : Multiset X}
    (h12 : SameSupport X₁ X₂) (h23 : SameSupport X₂ X₃) : SameSupport X₁ X₃ :=
  fun x => (h12 x).trans (h23 x)

private theorem exists_right_match {α : Type*} {cG : V → α} {cH : W → α}
    (hmulti : Finset.univ.val.map cG = Finset.univ.val.map cH) (v : V) :
    ∃ w : W, cH w = cG v := by
  have hmem : cG v ∈ Finset.univ.val.map cH := by
    rw [← hmulti, Multiset.mem_map]
    exact ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v), rfl⟩
  obtain ⟨w, -, hcw⟩ := Multiset.mem_map.mp hmem
  exact ⟨w, hcw⟩

private theorem exists_left_match {α : Type*} {cG : V → α} {cH : W → α}
    (hmulti : Finset.univ.val.map cG = Finset.univ.val.map cH) (w : W) :
    ∃ v : V, cG v = cH w := by
  have hmem : cH w ∈ Finset.univ.val.map cG := by
    rw [hmulti, Multiset.mem_map]
    exact ⟨w, Finset.mem_coe.mpr (Finset.mem_univ w), rfl⟩
  obtain ⟨v, -, hcv⟩ := Multiset.mem_map.mp hmem
  exact ⟨v, hcv⟩

private theorem map_eq_of_map_eq_fiberwise {X : Type*} {α β : Type*}
    (c : X → α) (g : X → β) (H : ∀ x y : X, c x = c y → g x = g y)
    (s t : Multiset X) (h : Multiset.map c s = Multiset.map c t) :
    Multiset.map g s = Multiset.map g t := by
  let q : X → Quotient (Setoid.ker c) := Quotient.mk _
  let c' : Quotient (Setoid.ker c) → α :=
    Quotient.lift c (fun x y hxy => hxy)
  let g' : Quotient (Setoid.ker c) → β :=
    Quotient.lift g (fun x y hxy => H x y hxy)
  have hc : c = c' ∘ q := rfl
  have hg : g = g' ∘ q := rfl
  have hc'inj : Function.Injective c' := by
    intro a b hab
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        apply Quotient.sound
        exact hab
  have h1 : Multiset.map c' (Multiset.map q s) =
      Multiset.map c' (Multiset.map q t) := by
    rw [Multiset.map_map, Multiset.map_map, ← hc]
    exact h
  have h2 : Multiset.map q s = Multiset.map q t :=
    Multiset.map_injective hc'inj h1
  calc Multiset.map g s = Multiset.map g' (Multiset.map q s) := by
        rw [Multiset.map_map, ← hg]
    _ = Multiset.map g' (Multiset.map q t) := by rw [h2]
    _ = Multiset.map g t := by rw [Multiset.map_map, ← hg]

private theorem map_eq_of_map_eq_cross {X Y : Type*} {α β : Type*}
    {cG : X → α} {cH : Y → α} {gG : X → β} {gH : Y → β}
    {s : Multiset X} {t : Multiset Y}
    (hmulti : Multiset.map cG s = Multiset.map cH t)
    (hcross : ∀ x y, cG x = cH y → gG x = gH y)
    (hleft : ∀ x x', cG x = cG x' → gG x = gG x')
    (hright : ∀ y y', cH y = cH y' → gH y = gH y') :
    Multiset.map gG s = Multiset.map gH t := by
  have hci : (Sum.elim cG cH) ∘ Sum.inl = cG := rfl
  have hco : (Sum.elim cG cH) ∘ Sum.inr = cH := rfl
  have hgi : (Sum.elim gG gH) ∘ Sum.inl = gG := rfl
  have hgo : (Sum.elim gG gH) ∘ Sum.inr = gH := rfl
  have hST : Multiset.map (Sum.elim cG cH) (Multiset.map Sum.inl s) =
      Multiset.map (Sum.elim cG cH) (Multiset.map Sum.inr t) := by
    rw [Multiset.map_map, Multiset.map_map, hci, hco]
    exact hmulti
  have hfib : ∀ x y : X ⊕ Y, Sum.elim cG cH x = Sum.elim cG cH y →
      Sum.elim gG gH x = Sum.elim gG gH y := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact hleft x y h
      | inr y => exact hcross x y h
    | inr x =>
      cases y with
      | inl y => exact (hcross y x h.symm).symm
      | inr y => exact hright x y h
  have hcon := map_eq_of_map_eq_fiberwise (Sum.elim cG cH) (Sum.elim gG gH)
    hfib _ _ hST
  rw [Multiset.map_map, Multiset.map_map, hgi, hgo] at hcon
  exact hcon

/-- With distribution-invariant layers below the depth, a common
distribution-equitable pair forces equal graph embeddings. Hypotheses: invariance
for every `k < depth` and `IsCommonDistributionEquitable`; both graphs share the
layers, encoder, depth, and readout, over finite vertex types with decidable
adjacency. -/
theorem graphEmbedding_eq_of_isCommonDistributionEquitable
    {C : Type*} {F : ℕ → Type u} {O : Type*} {α : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (layers : (k : ℕ) → Layer (F k) (F (k + 1)))
    (depth : ℕ)
    (hinv : ∀ k < depth, IsDistributionInvariant (layers k))
    (φ0 : C → F 0) (initialG : V → C) (initialH : W → C)
    (cG : V → α) (cH : W → α)
    (h : IsCommonDistributionEquitable G H initialG initialH cG cH)
    (readout : Multiset (F depth) → O) :
    graphEmbedding G layers (φ0 ∘ initialG) depth readout =
      graphEmbedding H layers (φ0 ∘ initialH) depth readout := by
  obtain ⟨hmulti, hinit, hnb⟩ := h
  have hall : ∀ k, k ≤ depth →
      (∀ v w, cG v = cH w →
        nodeFeatures G layers (φ0 ∘ initialG) k v =
        nodeFeatures H layers (φ0 ∘ initialH) k w) ∧
      (∀ v₁ v₂, cG v₁ = cG v₂ →
        nodeFeatures G layers (φ0 ∘ initialG) k v₁ =
        nodeFeatures G layers (φ0 ∘ initialG) k v₂) ∧
      (∀ w₁ w₂, cH w₁ = cH w₂ →
        nodeFeatures H layers (φ0 ∘ initialH) k w₁ =
        nodeFeatures H layers (φ0 ∘ initialH) k w₂) ∧
      Finset.univ.val.map (nodeFeatures G layers (φ0 ∘ initialG) k) =
      Finset.univ.val.map (nodeFeatures H layers (φ0 ∘ initialH) k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hA : ∀ v w, cG v = cH w →
          (φ0 ∘ initialG) v = (φ0 ∘ initialH) w := by
        intro v w hvw
        simp only [Function.comp_apply]
        rw [hinit v w hvw]
      have hB : ∀ v₁ v₂, cG v₁ = cG v₂ →
          (φ0 ∘ initialG) v₁ = (φ0 ∘ initialG) v₂ := by
        intro v₁ v₂ huv
        obtain ⟨w, hcw⟩ := exists_right_match hmulti v₁
        have e1 := hinit v₁ w hcw.symm
        have e2 := hinit v₂ w (huv.symm.trans hcw.symm)
        simp only [Function.comp_apply]
        rw [e1, e2]
      have hC : ∀ w₁ w₂, cH w₁ = cH w₂ →
          (φ0 ∘ initialH) w₁ = (φ0 ∘ initialH) w₂ := by
        intro w₁ w₂ huv
        obtain ⟨v, hcv⟩ := exists_left_match hmulti w₁
        have e1 := hinit v w₁ hcv
        have e2 := hinit v w₂ (hcv.trans huv)
        simp only [Function.comp_apply]
        rw [← e1, ← e2]
      have hD := map_eq_of_map_eq_cross (s := Finset.univ.val)
        (t := Finset.univ.val) hmulti hA hB hC
      simp only [nodeFeatures] at hA hB hC hD ⊢
      exact ⟨hA, hB, hC, hD⟩
    | succ k ih =>
      intro hle
      have hkle : k ≤ depth := by omega
      have hklt : k < depth := by omega
      obtain ⟨ihA, ihB, ihC, _⟩ := ih hkle
      have hinvk := hinv k hklt
      have hA : ∀ v w, cG v = cH w →
          nodeFeatures G layers (φ0 ∘ initialG) (k + 1) v =
          nodeFeatures H layers (φ0 ∘ initialH) (k + 1) w := by
        intro v w hvw
        simp only [nodeFeatures, Layer.step, neighborFeatures]
        have hold := ihA v w hvw
        rw [hold]
        apply congrArg _ _
        apply hinvk
        have hdist := hnb v w hvw
        simp only [neighborFeatures] at hdist
        obtain ⟨hempty_c, hcard_c⟩ := hdist
        constructor
        · have eGk : (G.neighborFinset v).val.map
              (nodeFeatures G layers (φ0 ∘ initialG) k) = 0 ↔
              (G.neighborFinset v).val = 0 := by
            rw [← Multiset.card_eq_zero, ← Multiset.card_eq_zero,
              Multiset.card_map]
          have eHk : (H.neighborFinset w).val.map
              (nodeFeatures H layers (φ0 ∘ initialH) k) = 0 ↔
              (H.neighborFinset w).val = 0 := by
            rw [← Multiset.card_eq_zero, ← Multiset.card_eq_zero,
              Multiset.card_map]
          have eGc : (G.neighborFinset v).val.map cG = 0 ↔
              (G.neighborFinset v).val = 0 := by
            rw [← Multiset.card_eq_zero, ← Multiset.card_eq_zero,
              Multiset.card_map]
          have eHc : (H.neighborFinset w).val.map cH = 0 ↔
              (H.neighborFinset w).val = 0 := by
            rw [← Multiset.card_eq_zero, ← Multiset.card_eq_zero,
              Multiset.card_map]
          exact eGk.trans (eGc.symm.trans (hempty_c.trans
            (eHc.trans eHk.symm)))
        · have hcardGk : ((G.neighborFinset v).val.map
              (nodeFeatures G layers (φ0 ∘ initialG) k)).card =
              (G.neighborFinset v).card := by
            simp
          have hcardHk : ((H.neighborFinset w).val.map
              (nodeFeatures H layers (φ0 ∘ initialH) k)).card =
              (H.neighborFinset w).card := by
            simp
          have hcardGc : ((G.neighborFinset v).val.map cG).card =
              (G.neighborFinset v).card := by
            simp
          have hcardHc : ((H.neighborFinset w).val.map cH).card =
              (H.neighborFinset w).card := by
            simp
          rw [hcardHk, hcardGk]
          have hcc : (H.neighborFinset w).card •
              ((G.neighborFinset v).val.map cG) =
              (G.neighborFinset v).card •
              ((H.neighborFinset w).val.map cH) := by
            rw [← hcardHc, ← hcardGc]
            exact hcard_c
          have hmulti : Multiset.map cG
              ((H.neighborFinset w).card • (G.neighborFinset v).val) =
              Multiset.map cH
              ((G.neighborFinset v).card • (H.neighborFinset w).val) := by
            rw [Multiset.map_nsmul, Multiset.map_nsmul]
            exact hcc
          have hcon := map_eq_of_map_eq_cross (s :=
              (H.neighborFinset w).card • (G.neighborFinset v).val)
            (t := (G.neighborFinset v).card • (H.neighborFinset w).val)
            hmulti ihA ihB ihC
          rw [Multiset.map_nsmul, Multiset.map_nsmul] at hcon
          exact hcon
      have hB : ∀ v₁ v₂, cG v₁ = cG v₂ →
          nodeFeatures G layers (φ0 ∘ initialG) (k + 1) v₁ =
          nodeFeatures G layers (φ0 ∘ initialG) (k + 1) v₂ := by
        intro v₁ v₂ huv
        simp only [nodeFeatures, Layer.step, neighborFeatures]
        have hold := ihB v₁ v₂ huv
        rw [hold]
        apply congrArg _ _
        apply hinvk
        obtain ⟨w, hcw⟩ := exists_right_match hmulti v₁
        have h1 := hnb v₁ w hcw.symm
        have h2 := hnb v₂ w (huv.symm.trans hcw.symm)
        have hdist0 := SameDistribution_trans h1
          (SameDistribution_symm h2)
        simp only [neighborFeatures] at hdist0
        obtain ⟨hempty_c, hcard_c⟩ := hdist0
        constructor
        · have e1k : (G.neighborFinset v₁).val.map
              (nodeFeatures G layers (φ0 ∘ initialG) k) = 0 ↔
              (G.neighborFinset v₁).val = 0 := by
            rw [← Multiset.card_eq_zero, ← Multiset.card_eq_zero,
              Multiset.card_map]
          have e2k : (G.neighborFinset v₂).val.map
              (nodeFeatures G layers (φ0 ∘ initialG) k) = 0 ↔
              (G.neighborFinset v₂).val = 0 := by
            rw [← Multiset.card_eq_zero, ← Multiset.card_eq_zero,
              Multiset.card_map]
          have e1c : (G.neighborFinset v₁).val.map cG = 0 ↔
              (G.neighborFinset v₁).val = 0 := by
            rw [← Multiset.card_eq_zero, ← Multiset.card_eq_zero,
              Multiset.card_map]
          have e2c : (G.neighborFinset v₂).val.map cG = 0 ↔
              (G.neighborFinset v₂).val = 0 := by
            rw [← Multiset.card_eq_zero, ← Multiset.card_eq_zero,
              Multiset.card_map]
          exact e1k.trans (e1c.symm.trans (hempty_c.trans
            (e2c.trans e2k.symm)))
        · have hcard1k : ((G.neighborFinset v₁).val.map
              (nodeFeatures G layers (φ0 ∘ initialG) k)).card =
              (G.neighborFinset v₁).card := by
            simp
          have hcard2k : ((G.neighborFinset v₂).val.map
              (nodeFeatures G layers (φ0 ∘ initialG) k)).card =
              (G.neighborFinset v₂).card := by
            simp
          have hcard1c : ((G.neighborFinset v₁).val.map cG).card =
              (G.neighborFinset v₁).card := by
            simp
          have hcard2c : ((G.neighborFinset v₂).val.map cG).card =
              (G.neighborFinset v₂).card := by
            simp
          rw [hcard2k, hcard1k]
          have hcc : (G.neighborFinset v₂).card •
              ((G.neighborFinset v₁).val.map cG) =
              (G.neighborFinset v₁).card •
              ((G.neighborFinset v₂).val.map cG) := by
            rw [← hcard2c, ← hcard1c]
            exact hcard_c
          have hmulti : Multiset.map cG
              ((G.neighborFinset v₂).card • (G.neighborFinset v₁).val) =
              Multiset.map cG
              ((G.neighborFinset v₁).card • (G.neighborFinset v₂).val) := by
            rw [Multiset.map_nsmul, Multiset.map_nsmul]
            exact hcc
          have hcon := map_eq_of_map_eq_fiberwise cG
            (nodeFeatures G layers (φ0 ∘ initialG) k) ihB _ _ hmulti
          rw [Multiset.map_nsmul, Multiset.map_nsmul] at hcon
          exact hcon
      have hC : ∀ w₁ w₂, cH w₁ = cH w₂ →
          nodeFeatures H layers (φ0 ∘ initialH) (k + 1) w₁ =
          nodeFeatures H layers (φ0 ∘ initialH) (k + 1) w₂ := by
        intro w₁ w₂ huv
        simp only [nodeFeatures, Layer.step, neighborFeatures]
        have hold := ihC w₁ w₂ huv
        rw [hold]
        apply congrArg _ _
        apply hinvk
        obtain ⟨v, hcv⟩ := exists_left_match hmulti w₁
        have h1 := hnb v w₁ hcv
        have h2 := hnb v w₂ (hcv.trans huv)
        have hdist0 := SameDistribution_trans
          (SameDistribution_symm h1) h2
        simp only [neighborFeatures] at hdist0
        obtain ⟨hempty_c, hcard_c⟩ := hdist0
        constructor
        · have e1k : (H.neighborFinset w₁).val.map
              (nodeFeatures H layers (φ0 ∘ initialH) k) = 0 ↔
              (H.neighborFinset w₁).val = 0 := by
            rw [← Multiset.card_eq_zero, ← Multiset.card_eq_zero,
              Multiset.card_map]
          have e2k : (H.neighborFinset w₂).val.map
              (nodeFeatures H layers (φ0 ∘ initialH) k) = 0 ↔
              (H.neighborFinset w₂).val = 0 := by
            rw [← Multiset.card_eq_zero, ← Multiset.card_eq_zero,
              Multiset.card_map]
          have e1c : (H.neighborFinset w₁).val.map cH = 0 ↔
              (H.neighborFinset w₁).val = 0 := by
            rw [← Multiset.card_eq_zero, ← Multiset.card_eq_zero,
              Multiset.card_map]
          have e2c : (H.neighborFinset w₂).val.map cH = 0 ↔
              (H.neighborFinset w₂).val = 0 := by
            rw [← Multiset.card_eq_zero, ← Multiset.card_eq_zero,
              Multiset.card_map]
          exact e1k.trans (e1c.symm.trans (hempty_c.trans
            (e2c.trans e2k.symm)))
        · have hcard1k : ((H.neighborFinset w₁).val.map
              (nodeFeatures H layers (φ0 ∘ initialH) k)).card =
              (H.neighborFinset w₁).card := by
            simp
          have hcard2k : ((H.neighborFinset w₂).val.map
              (nodeFeatures H layers (φ0 ∘ initialH) k)).card =
              (H.neighborFinset w₂).card := by
            simp
          have hcard1c : ((H.neighborFinset w₁).val.map cH).card =
              (H.neighborFinset w₁).card := by
            simp
          have hcard2c : ((H.neighborFinset w₂).val.map cH).card =
              (H.neighborFinset w₂).card := by
            simp
          rw [hcard2k, hcard1k]
          have hcc : (H.neighborFinset w₂).card •
              ((H.neighborFinset w₁).val.map cH) =
              (H.neighborFinset w₁).card •
              ((H.neighborFinset w₂).val.map cH) := by
            rw [← hcard2c, ← hcard1c]
            exact hcard_c
          have hmulti : Multiset.map cH
              ((H.neighborFinset w₂).card • (H.neighborFinset w₁).val) =
              Multiset.map cH
              ((H.neighborFinset w₁).card • (H.neighborFinset w₂).val) := by
            rw [Multiset.map_nsmul, Multiset.map_nsmul]
            exact hcc
          have hcon := map_eq_of_map_eq_fiberwise cH
            (nodeFeatures H layers (φ0 ∘ initialH) k) ihC _ _ hmulti
          rw [Multiset.map_nsmul, Multiset.map_nsmul] at hcon
          exact hcon
      have hD := map_eq_of_map_eq_cross (s := Finset.univ.val)
        (t := Finset.univ.val) hmulti hA hB hC
      exact ⟨hA, hB, hC, hD⟩
  obtain ⟨_, _, _, hD⟩ := hall depth le_rfl
  simp only [graphEmbedding]
  rw [hD]

private def c4dist : SimpleGraph (Fin 4) where
  Adj v w :=
    (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) ∨ (v = 1 ∧ w = 2) ∨
    (v = 2 ∧ w = 1) ∨ (v = 2 ∧ w = 3) ∨ (v = 3 ∧ w = 2) ∨
    (v = 3 ∧ w = 0) ∨ (v = 0 ∧ w = 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private def stardist : SimpleGraph (Fin 4) where
  Adj v w :=
    (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) ∨ (v = 0 ∧ w = 2) ∨
    (v = 2 ∧ w = 0) ∨ (v = 0 ∧ w = 3) ∨ (v = 3 ∧ w = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel c4dist.Adj := fun v w => by
  change Decidable ((v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) ∨ (v = 1 ∧ w = 2) ∨
    (v = 2 ∧ w = 1) ∨ (v = 2 ∧ w = 3) ∨ (v = 3 ∧ w = 2) ∨
    (v = 3 ∧ w = 0) ∨ (v = 0 ∧ w = 3))
  infer_instance

private instance : DecidableRel stardist.Adj := fun v w => by
  change Decidable ((v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) ∨ (v = 0 ∧ w = 2) ∨
    (v = 2 ∧ w = 0) ∨ (v = 0 ∧ w = 3) ∨ (v = 3 ∧ w = 0))
  infer_instance

/-- Some two 4-vertex graphs distinguished by 1-WL at every positive depth receive
equal embeddings from every distribution-invariant network at every depth with any
encoder and readout. The theorem takes no hypotheses. The WL distinguishing at all
depths `1 ≤ depth` and the quantification over distribution-invariant layers,
encoders, depths, and readouts are part of the conclusion. -/
theorem exists_wlDistinguishesAt_isDistributionInvariant_graphEmbedding_eq :
    ∃ (G H : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (initialG initialH : Fin 4 → ℕ),
      (∀ depth : ℕ, 1 ≤ depth → wlDistinguishesAt G H initialG initialH depth) ∧
      ∀ {F : ℕ → Type u} (layers : (k : ℕ) → Layer (F k) (F (k + 1))),
        (∀ k : ℕ, IsDistributionInvariant (layers k)) →
        ∀ (φ0 : ℕ → F 0) (depth : ℕ) {O : Type*} (readout : Multiset (F depth) → O),
          graphEmbedding G layers (φ0 ∘ initialG) depth readout =
            graphEmbedding H layers (φ0 ∘ initialH) depth readout := by
  refine ⟨c4dist, stardist, inferInstance, inferInstance, fun _ => 0, fun _ => 0,
    ?_, ?_⟩
  · have hdeg : Finset.univ.val.map (fun v : Fin 4 =>
        (c4dist.neighborFinset v).card) ≠ Finset.univ.val.map
        (fun v : Fin 4 => (stardist.neighborFinset v).card) := by
      decide
    have h1 : wlDistinguishesAt c4dist stardist (fun _ => (0 : ℕ))
        (fun _ => (0 : ℕ)) 1 := by
      intro heq
      have hmap := congrArg (Multiset.map fun c : WLColor ℕ 1 => c.2.card)
        heq
      have eG : Multiset.map (fun c : WLColor ℕ 1 => c.2.card)
          (wlColors c4dist (fun _ => (0 : ℕ)) 1) =
          Finset.univ.val.map fun v : Fin 4 =>
            (c4dist.neighborFinset v).card := by
        simp only [wlColors, Multiset.map_map]
        apply Multiset.map_congr rfl
        intro v _
        simp only [Function.comp_apply, wlColor, nodeFeatures, Layer.step,
          neighborFeatures, id_eq, WLColor]
        simp only [Multiset.card_map]
        rfl
      have eH : Multiset.map (fun c : WLColor ℕ 1 => c.2.card)
          (wlColors stardist (fun _ => (0 : ℕ)) 1) =
          Finset.univ.val.map fun v : Fin 4 =>
            (stardist.neighborFinset v).card := by
        simp only [wlColors, Multiset.map_map]
        apply Multiset.map_congr rfl
        intro v _
        simp only [Function.comp_apply, wlColor, nodeFeatures, Layer.step,
          neighborFeatures, id_eq, WLColor]
        simp only [Multiset.card_map]
        rfl
      rw [eG, eH] at hmap
      exact hdeg hmap
    intro depth hdepth
    exact wlDistinguishesAt_mono c4dist stardist _ _ hdepth h1
  · intro F layers hinv φ0 depth readout
    have hinv' : ∀ k < depth, IsDistributionInvariant (layers k) := by
      intro k _
      exact hinv k
    apply graphEmbedding_eq_of_isCommonDistributionEquitable _ _ _ _ hinv' _ _ _
      (fun _ => ()) (fun _ => ())
    refine ⟨rfl, ?_, ?_⟩
    · intro v w _
      rfl
    · intro v w _
      have hposG : ∀ u : Fin 4, 0 < (c4dist.neighborFinset u).card := by
        decide
      have hposH : ∀ u : Fin 4, 0 < (stardist.neighborFinset u).card := by
        decide
      have hposGv := hposG v
      have hposHw := hposH w
      have hG : (c4dist.neighborFinset v).val.map (fun _ => ()) =
          (c4dist.neighborFinset v).card • ({()} : Multiset Unit) := by
        rw [Multiset.map_const', ← Multiset.nsmul_singleton]
        simp
      have hH : (stardist.neighborFinset w).val.map (fun _ => ()) =
          (stardist.neighborFinset w).card • ({()} : Multiset Unit) := by
        rw [Multiset.map_const', ← Multiset.nsmul_singleton]
        simp
      have h1 := sameDistribution_nsmul ({()} : Multiset Unit) hposGv
      have h2 := sameDistribution_nsmul ({()} : Multiset Unit) hposHw
      have hdist := SameDistribution_trans (SameDistribution_symm h1) h2
      simp only [neighborFeatures] at hdist ⊢
      rw [hG, hH]
      exact hdist

/-- Coordinatewise-max aggregation agrees on multisets with the same support.
Hypothesis: `SameSupport X₁ X₂`. -/
theorem vecMax_eq_of_sameSupport {X ι : Type*} (f : X → ι → ℝ)
    {X₁ X₂ : Multiset X} (h : SameSupport X₁ X₂) :
    vecMax f X₁ = vecMax f X₂ := by
  unfold vecMax
  have heq : {x | x ∈ X₁} = {x | x ∈ X₂} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact h x
  rw [heq]

/-- Over a countable type, some sequence-valued encoder makes coordinatewise-max
aggregation agree exactly on same-support pairs. Hypothesis: `Countable X`. -/
theorem exists_vecMax_eq_iff_sameSupport {X : Type u} [Countable X] :
    ∃ f : X → ℕ → ℝ, ∀ X₁ X₂ : Multiset X,
      vecMax f X₁ = vecMax f X₂ ↔ SameSupport X₁ X₂ := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat X
  let f : X → ℕ → ℝ := fun x i => if i = e x then 1 else 0
  refine ⟨f, fun X₁ X₂ => ⟨?_, fun h => vecMax_eq_of_sameSupport f h⟩⟩
  intro hmax x
  have hfun := congrArg (fun g : ℕ → ℝ => g (e x)) hmax
  have hmem : ∀ M : Multiset X, x ∈ M ↔ vecMax f M (e x) = 1 := by
    intro M
    constructor
    · intro hx
      have h1mem : (1 : ℝ) ∈ (fun y => f y (e x)) '' {y | y ∈ M} := by
        refine ⟨x, hx, ?_⟩
        simp [f]
      have hub : ∀ y ∈ (fun y => f y (e x)) '' {y | y ∈ M}, y ≤ 1 := by
        intro y hy
        obtain ⟨z, _, rfl⟩ := hy
        simp only [f]
        split_ifs with hi
        · exact le_refl 1
        · exact zero_le_one
      have hg : IsGreatest ((fun y => f y (e x)) '' {y | y ∈ M}) 1 :=
        ⟨h1mem, hub⟩
      have hsup := hg.csSup_eq
      unfold vecMax at hsup ⊢
      rw [hsup]
    · intro h1
      by_contra hxne
      have hzero : ∀ y ∈ M, f y (e x) = 0 := by
        intro y hy
        simp only [f]
        apply ite_eq_right
        intro heq
        apply hxne
        have hxy : x = y := he heq
        rw [hxy]
        exact hy
      have himg : (fun y => f y (e x)) '' {y | y ∈ M} ⊆ {(0 : ℝ)} := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := hy
        simp only [Set.mem_singleton_iff]
        exact hzero z hz
      by_cases hne : M = 0
      · have hempty : (fun y => f y (e x)) '' {y | y ∈ M} = ∅ := by
          rw [hne]
          simp
        unfold vecMax at h1
        rw [hempty, Real.sSup_empty] at h1
        norm_num at h1
      · have hsub : (fun y => f y (e x)) '' {y | y ∈ M} = {(0 : ℝ)} := by
          apply Set.eq_singleton_iff_unique_mem.mpr
          constructor
          · obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
            have hz := hzero y hy
            rw [← hz]
            exact ⟨y, hy, rfl⟩
          · intro y hy
            exact himg hy
        unfold vecMax at h1
        rw [hsub, csSup_singleton] at h1
        norm_num at h1
  have hmem1 : x ∈ X₁ ↔ vecMax f X₁ (e x) = 1 := hmem X₁
  have hmem2 : x ∈ X₂ ↔ vecMax f X₂ (e x) = 1 := hmem X₂
  rw [hmem1, hmem2, hfun]

/-- Over an infinite type, no finite-dimensional encoder makes coordinatewise-max
aggregation agree exactly on same-support pairs. Hypotheses: `Infinite X`, for
every dimension `n`. -/
theorem not_exists_fin_vecMax_eq_iff_sameSupport {X : Type u} [Infinite X] (n : ℕ) :
    ¬ ∃ f : X → Fin n → ℝ, ∀ X₁ X₂ : Multiset X,
      vecMax f X₁ = vecMax f X₂ ↔ SameSupport X₁ X₂ := by
  classical
  rintro ⟨f, hf⟩
  by_cases hn : n = 0
  · subst hn
    obtain ⟨a, _⟩ := Infinite.exists_notMem_finset (∅ : Finset X)
    have hmax : vecMax f (0 : Multiset X) = vecMax f ({a} : Multiset X) := by
      apply Subsingleton.elim
    have hnsupp : ¬ SameSupport (0 : Multiset X) ({a} : Multiset X) := by
      intro hsupp
      have hmem := hsupp a
      simp at hmem
    exact hnsupp ((hf _ _).mp hmax)
  · let emb := Infinite.natEmbedding X
    let s : Finset X := (Finset.range (n + 1)).map emb
    have hscard : s.card = n + 1 := by
      rw [Finset.card_map, Finset.card_range]
    have hMne : s.val ≠ (0 : Multiset X) := by
      intro hzero
      have hcard := congrArg Multiset.card hzero
      rw [Multiset.card_zero] at hcard
      have hval : s.val.card = s.card := rfl
      rw [hval, hscard] at hcard
      omega
    have hwit : ∀ i : Fin n, ∃ y : X, y ∈ s ∧ f y i = vecMax f s.val i := by
      intro i
      have hg := vecMax_isGreatest f hMne i
      obtain ⟨hmem, _⟩ := hg
      obtain ⟨y, hy_mem, hy_eq⟩ := hmem
      have hym : y ∈ s.val := hy_mem
      rw [Finset.mem_val] at hym
      exact ⟨y, hym, hy_eq⟩
    choose w hw using hwit
    let t : Finset X := Finset.univ.image w
    have htcard : t.card ≤ n := by
      calc t.card ≤ Finset.univ.card := Finset.card_image_le
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    obtain ⟨x, hxs, hxt⟩ : ∃ x : X, x ∈ s ∧ x ∉ t := by
      by_contra hex
      have hsub : s ⊆ t := by
        intro y hy
        by_contra hnt
        exact hex ⟨y, hy, hnt⟩
      have hle := Finset.card_le_card hsub
      omega
    have hmax_eq : vecMax f s.val = vecMax f (s.erase x).val := by
      funext i
      obtain ⟨hwmem, hweq⟩ := hw i
      have hwne : w i ≠ x := by
        intro heq
        apply hxt
        rw [← heq]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      have hwmem2 : w i ∈ s.erase x := Finset.mem_erase.mpr ⟨hwne, hwmem⟩
      have hg1 := vecMax_isGreatest f hMne i
      have hgreatest1 : IsGreatest ((fun y => f y i) '' {y | y ∈ s.val})
          (f (w i) i) := by
        constructor
        · refine ⟨w i, ?_, rfl⟩
          change w i ∈ s.val
          rw [Finset.mem_val]
          exact hwmem
        · intro y hy
          obtain ⟨z, hz, rfl⟩ := hy
          have hmem : f z i ∈ (fun y => f y i) '' {y | y ∈ s.val} :=
            ⟨z, hz, rfl⟩
          have hle := hg1.2 hmem
          rw [← hweq] at hle
          change f z i ≤ f (w i) i at hle
          exact hle
      have hgreatest2 : IsGreatest ((fun y => f y i) '' {y | y ∈ (s.erase x).val})
          (f (w i) i) := by
        constructor
        · refine ⟨w i, ?_, rfl⟩
          change w i ∈ (s.erase x).val
          rw [Finset.mem_val]
          exact hwmem2
        · intro y hy
          obtain ⟨z, hz, rfl⟩ := hy
          have hz1 : z ∈ s.val := by
            have hz2 : z ∈ (s.erase x).val := hz
            rw [Finset.mem_val] at hz2 ⊢
            exact Finset.mem_of_mem_erase hz2
          have hmem : f z i ∈ (fun y => f y i) '' {y | y ∈ s.val} :=
            ⟨z, hz1, rfl⟩
          have hle := hg1.2 hmem
          rw [← hweq] at hle
          change f z i ≤ f (w i) i at hle
          exact hle
      have e1 := hgreatest1.csSup_eq
      have e2 := hgreatest2.csSup_eq
      unfold vecMax at e1 e2 ⊢
      rw [e1, e2]
    have hnsupp : ¬ SameSupport s.val (s.erase x).val := by
      intro hsupp
      have h1 : x ∈ s.val := by rw [Finset.mem_val]; exact hxs
      have h2 : x ∉ (s.erase x).val := by
        intro hcon
        rw [Finset.mem_val] at hcon
        exact Finset.notMem_erase x s hcon
      exact h2 ((hsupp x).mp h1)
    exact hnsupp ((hf _ _).mp hmax_eq)

/-- A layer is support invariant when its aggregator agrees on all same-support
pairs. Needs no hypotheses beyond the layer. -/
def IsSupportInvariant {F H : Type u} (layer : Layer F H) : Prop :=
  ∀ X₁ X₂ : Multiset F, SameSupport X₁ X₂ → layer.aggregate X₁ = layer.aggregate X₂

/-- Every max layer is support invariant. Needs no algebraic hypotheses. -/
theorem isSupportInvariant_maxLayer {F H ι : Type u}
    (f : F → ι → ℝ) (combine : F → (ι → ℝ) → H) :
    IsSupportInvariant (maxLayer f combine) := by
  intro X₁ X₂ h
  exact vecMax_eq_of_sameSupport f h

/-- Every support-invariant layer is distribution invariant. Hypothesis:
`IsSupportInvariant layer`. -/
theorem IsSupportInvariant.isDistributionInvariant {F H : Type u} {layer : Layer F H}
    (h : IsSupportInvariant layer) :
    IsDistributionInvariant layer := by
  intro X₁ X₂ hd
  exact h X₁ X₂ hd.sameSupport

/-- A common support-equitable pair of colorings equates the whole vertex-color
multisets of the two graphs unconditionally, and compares vertices conditionally:
for each vertex of `G` and vertex of `H` with equal coloring values, their initial
colors agree and their multisets of neighbor colors have the same support. No such
pairwise assertion is made for vertices of unequal colors. Needs finite vertex types
(`Fintype V`, `Fintype W`) and decidable adjacency (`DecidableRel G.Adj`,
`DecidableRel H.Adj`). -/
def IsCommonSupportEquitable {C : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (initialG : V → C) (initialH : W → C) {α : Type*} (cG : V → α) (cH : W → α) : Prop :=
  Finset.univ.val.map cG = Finset.univ.val.map cH ∧
    (∀ (v : V) (w : W), cG v = cH w → initialG v = initialH w) ∧
    (∀ (v : V) (w : W), cG v = cH w →
      SameSupport (neighborFeatures G cG v) (neighborFeatures H cH w))

/-- With support-invariant layers below the depth, a common support-equitable pair
forces equal graph embeddings. Hypotheses: invariance for every `k < depth` and
`IsCommonSupportEquitable`; both graphs share the layers, encoder, depth, and
readout, over finite vertex types with decidable adjacency. -/
theorem graphEmbedding_eq_of_isCommonSupportEquitable
    {C : Type*} {F : ℕ → Type u} {O : Type*} {α : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (layers : (k : ℕ) → Layer (F k) (F (k + 1)))
    (depth : ℕ)
    (hinv : ∀ k < depth, IsSupportInvariant (layers k))
    (φ0 : C → F 0) (initialG : V → C) (initialH : W → C)
    (cG : V → α) (cH : W → α)
    (h : IsCommonSupportEquitable G H initialG initialH cG cH)
    (readout : Multiset (F depth) → O) :
    graphEmbedding G layers (φ0 ∘ initialG) depth readout =
      graphEmbedding H layers (φ0 ∘ initialH) depth readout := by
  obtain ⟨hmulti, hinit, hnb⟩ := h
  have hall : ∀ k, k ≤ depth →
      (∀ v w, cG v = cH w →
        nodeFeatures G layers (φ0 ∘ initialG) k v =
        nodeFeatures H layers (φ0 ∘ initialH) k w) ∧
      (∀ v₁ v₂, cG v₁ = cG v₂ →
        nodeFeatures G layers (φ0 ∘ initialG) k v₁ =
        nodeFeatures G layers (φ0 ∘ initialG) k v₂) ∧
      (∀ w₁ w₂, cH w₁ = cH w₂ →
        nodeFeatures H layers (φ0 ∘ initialH) k w₁ =
        nodeFeatures H layers (φ0 ∘ initialH) k w₂) ∧
      Finset.univ.val.map (nodeFeatures G layers (φ0 ∘ initialG) k) =
      Finset.univ.val.map (nodeFeatures H layers (φ0 ∘ initialH) k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hA : ∀ v w, cG v = cH w →
          (φ0 ∘ initialG) v = (φ0 ∘ initialH) w := by
        intro v w hvw
        simp only [Function.comp_apply]
        rw [hinit v w hvw]
      have hB : ∀ v₁ v₂, cG v₁ = cG v₂ →
          (φ0 ∘ initialG) v₁ = (φ0 ∘ initialG) v₂ := by
        intro v₁ v₂ huv
        obtain ⟨w, hcw⟩ := exists_right_match hmulti v₁
        have e1 := hinit v₁ w hcw.symm
        have e2 := hinit v₂ w (huv.symm.trans hcw.symm)
        simp only [Function.comp_apply]
        rw [e1, e2]
      have hC : ∀ w₁ w₂, cH w₁ = cH w₂ →
          (φ0 ∘ initialH) w₁ = (φ0 ∘ initialH) w₂ := by
        intro w₁ w₂ huv
        obtain ⟨v, hcv⟩ := exists_left_match hmulti w₁
        have e1 := hinit v w₁ hcv
        have e2 := hinit v w₂ (hcv.trans huv)
        simp only [Function.comp_apply]
        rw [← e1, ← e2]
      have hD := map_eq_of_map_eq_cross (s := Finset.univ.val)
        (t := Finset.univ.val) hmulti hA hB hC
      simp only [nodeFeatures] at hA hB hC hD ⊢
      exact ⟨hA, hB, hC, hD⟩
    | succ k ih =>
      intro hle
      have hkle : k ≤ depth := by omega
      have hklt : k < depth := by omega
      obtain ⟨ihA, ihB, ihC, _⟩ := ih hkle
      have hinvk := hinv k hklt
      have hA : ∀ v w, cG v = cH w →
          nodeFeatures G layers (φ0 ∘ initialG) (k + 1) v =
          nodeFeatures H layers (φ0 ∘ initialH) (k + 1) w := by
        intro v w hvw
        simp only [nodeFeatures, Layer.step, neighborFeatures]
        have hold := ihA v w hvw
        rw [hold]
        apply congrArg _ _
        apply hinvk
        have hsupp := hnb v w hvw
        simp only [neighborFeatures] at hsupp
        intro y
        constructor
        · intro hy
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hy
          have hamem : cG u ∈ (G.neighborFinset v).val.map cG :=
            Multiset.mem_map.mpr ⟨u, hu, rfl⟩
          have hamem2 := (hsupp (cG u)).mp hamem
          obtain ⟨u', hu', heq⟩ := Multiset.mem_map.mp hamem2
          have heq' : cG u = cH u' := heq.symm
          have hNeq := ihA u u' heq'
          rw [hNeq]
          exact Multiset.mem_map.mpr ⟨u', hu', rfl⟩
        · intro hy
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hy
          have hamem : cH u ∈ (H.neighborFinset w).val.map cH :=
            Multiset.mem_map.mpr ⟨u, hu, rfl⟩
          have hamem2 := (hsupp (cH u)).mpr hamem
          obtain ⟨u', hu', heq⟩ := Multiset.mem_map.mp hamem2
          have heq' : cG u' = cH u := heq
          have hNeq := ihA u' u heq'
          rw [← hNeq]
          exact Multiset.mem_map.mpr ⟨u', hu', rfl⟩
      have hB : ∀ v₁ v₂, cG v₁ = cG v₂ →
          nodeFeatures G layers (φ0 ∘ initialG) (k + 1) v₁ =
          nodeFeatures G layers (φ0 ∘ initialG) (k + 1) v₂ := by
        intro v₁ v₂ huv
        simp only [nodeFeatures, Layer.step, neighborFeatures]
        have hold := ihB v₁ v₂ huv
        rw [hold]
        apply congrArg _ _
        apply hinvk
        obtain ⟨w, hcw⟩ := exists_right_match hmulti v₁
        have h1 := hnb v₁ w hcw.symm
        have h2 := hnb v₂ w (huv.symm.trans hcw.symm)
        have hsupp0 := SameSupport_trans h1 (SameSupport_symm h2)
        simp only [neighborFeatures] at hsupp0
        intro y
        constructor
        · intro hy
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hy
          have hamem : cG u ∈ (G.neighborFinset v₁).val.map cG :=
            Multiset.mem_map.mpr ⟨u, hu, rfl⟩
          have hamem2 := (hsupp0 (cG u)).mp hamem
          obtain ⟨u', hu', heq⟩ := Multiset.mem_map.mp hamem2
          have heq' : cG u = cG u' := heq.symm
          have hNeq := ihB u u' heq'
          rw [hNeq]
          exact Multiset.mem_map.mpr ⟨u', hu', rfl⟩
        · intro hy
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hy
          have hamem : cG u ∈ (G.neighborFinset v₂).val.map cG :=
            Multiset.mem_map.mpr ⟨u, hu, rfl⟩
          have hamem2 := (hsupp0 (cG u)).mpr hamem
          obtain ⟨u', hu', heq⟩ := Multiset.mem_map.mp hamem2
          have heq' : cG u' = cG u := heq
          have hNeq := ihB u' u heq'
          rw [← hNeq]
          exact Multiset.mem_map.mpr ⟨u', hu', rfl⟩
      have hC : ∀ w₁ w₂, cH w₁ = cH w₂ →
          nodeFeatures H layers (φ0 ∘ initialH) (k + 1) w₁ =
          nodeFeatures H layers (φ0 ∘ initialH) (k + 1) w₂ := by
        intro w₁ w₂ huv
        simp only [nodeFeatures, Layer.step, neighborFeatures]
        have hold := ihC w₁ w₂ huv
        rw [hold]
        apply congrArg _ _
        apply hinvk
        obtain ⟨v, hcv⟩ := exists_left_match hmulti w₁
        have h1 := hnb v w₁ hcv
        have h2 := hnb v w₂ (hcv.trans huv)
        have hsupp0 := SameSupport_trans (SameSupport_symm h1) h2
        simp only [neighborFeatures] at hsupp0
        intro y
        constructor
        · intro hy
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hy
          have hamem : cH u ∈ (H.neighborFinset w₁).val.map cH :=
            Multiset.mem_map.mpr ⟨u, hu, rfl⟩
          have hamem2 := (hsupp0 (cH u)).mp hamem
          obtain ⟨u', hu', heq⟩ := Multiset.mem_map.mp hamem2
          have heq' : cH u = cH u' := heq.symm
          have hNeq := ihC u u' heq'
          rw [hNeq]
          exact Multiset.mem_map.mpr ⟨u', hu', rfl⟩
        · intro hy
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hy
          have hamem : cH u ∈ (H.neighborFinset w₂).val.map cH :=
            Multiset.mem_map.mpr ⟨u, hu, rfl⟩
          have hamem2 := (hsupp0 (cH u)).mpr hamem
          obtain ⟨u', hu', heq⟩ := Multiset.mem_map.mp hamem2
          have heq' : cH u' = cH u := heq
          have hNeq := ihC u' u heq'
          rw [← hNeq]
          exact Multiset.mem_map.mpr ⟨u', hu', rfl⟩
      have hD := map_eq_of_map_eq_cross (s := Finset.univ.val)
        (t := Finset.univ.val) hmulti hA hB hC
      exact ⟨hA, hB, hC, hD⟩
  obtain ⟨_, _, _, hD⟩ := hall depth le_rfl
  simp only [graphEmbedding]
  rw [hD]

private theorem down_meanAgg {X : Type*} (f : X → ULift.{u, 0} ℝ)
    (M : Multiset X) :
    (meanAgg f M).down = meanAgg (fun x => (f x).down) M := by
  have hsum : ∀ N : Multiset (ULift.{u, 0} ℝ),
      N.sum.down = (N.map ULift.down).sum := by
    intro N
    induction N using Multiset.induction_on with
    | empty => rfl
    | cons a s ih =>
      rw [Multiset.sum_cons, ULift.add_down, ih, Multiset.map_cons,
        Multiset.sum_cons]
  have hcomp : ULift.down ∘ f = fun x => (f x).down := rfl
  simp only [meanAgg, ULift.smul_down, hsum, Multiset.map_map, hcomp]

private theorem SameSupport_iff_toFinset_eq {X : Type*} [DecidableEq X]
    (M₁ M₂ : Multiset X) :
    SameSupport M₁ M₂ ↔ M₁.toFinset = M₂.toFinset := by
  constructor
  · intro h
    ext x
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset]
    exact h x
  · intro h x
    rw [← Multiset.mem_toFinset, ← Multiset.mem_toFinset, h]

private def gsep : SimpleGraph (Fin 4) where
  Adj v w :=
    (v = 2 ∧ w = 0) ∨ (v = 0 ∧ w = 2) ∨ (v = 2 ∧ w = 3) ∨
    (v = 3 ∧ w = 2) ∨ (v = 3 ∧ w = 1) ∨ (v = 1 ∧ w = 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private def hsep : SimpleGraph (Fin 4) where
  Adj v w :=
    (v = 2 ∧ w = 0) ∨ (v = 0 ∧ w = 2) ∨ (v = 2 ∧ w = 1) ∨
    (v = 1 ∧ w = 2) ∨ (v = 2 ∧ w = 3) ∨ (v = 3 ∧ w = 2) ∨
    (v = 3 ∧ w = 0) ∨ (v = 0 ∧ w = 3) ∨ (v = 3 ∧ w = 1) ∨
    (v = 1 ∧ w = 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel gsep.Adj := fun v w => by
  change Decidable ((v = 2 ∧ w = 0) ∨ (v = 0 ∧ w = 2) ∨ (v = 2 ∧ w = 3) ∨
    (v = 3 ∧ w = 2) ∨ (v = 3 ∧ w = 1) ∨ (v = 1 ∧ w = 3))
  infer_instance

private instance : DecidableRel hsep.Adj := fun v w => by
  change Decidable ((v = 2 ∧ w = 0) ∨ (v = 0 ∧ w = 2) ∨ (v = 2 ∧ w = 1) ∨
    (v = 1 ∧ w = 2) ∨ (v = 2 ∧ w = 3) ∨ (v = 3 ∧ w = 2) ∨
    (v = 3 ∧ w = 0) ∨ (v = 0 ∧ w = 3) ∨ (v = 3 ∧ w = 1) ∨
    (v = 1 ∧ w = 3))
  infer_instance

/-- Some two 4-vertex graphs distinguished by 1-WL at every positive depth are
separated by some distribution-invariant network at depth 1 yet confused by every
support-invariant network at every depth. The theorem takes no hypotheses. The WL
distinguishing at all depths `1 ≤ depth`, the separating distribution-invariant
witness at depth 1, and the confusion by every support-invariant network at every
depth are part of the conclusion. -/
theorem exists_distributionInvariant_separates_isSupportInvariant_graphEmbedding_eq :
    ∃ (G H : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (initialG initialH : Fin 4 → ℕ),
      (∀ depth : ℕ, 1 ≤ depth → wlDistinguishesAt G H initialG initialH depth) ∧
      (∃ (F : ℕ → Type u) (layers : (k : ℕ) → Layer (F k) (F (k + 1)))
        (φ0 : ℕ → F 0) (O : Type*) (readout : Multiset (F 1) → O),
        (∀ k : ℕ, IsDistributionInvariant (layers k)) ∧
        graphEmbedding G layers (φ0 ∘ initialG) 1 readout ≠
          graphEmbedding H layers (φ0 ∘ initialH) 1 readout) ∧
      ∀ {F : ℕ → Type u} (layers : (k : ℕ) → Layer (F k) (F (k + 1))),
        (∀ k : ℕ, IsSupportInvariant (layers k)) →
        ∀ (φ0 : ℕ → F 0) (depth : ℕ) {O : Type*} (readout : Multiset (F depth) → O),
          graphEmbedding G layers (φ0 ∘ initialG) depth readout =
            graphEmbedding H layers (φ0 ∘ initialH) depth readout := by
  let init : Fin 4 → ℕ := fun v => if v = 0 then 0 else if v = 1 then 0 else 1
  refine ⟨gsep, hsep, inferInstance, inferInstance, init, init, ?_, ?_, ?_⟩
  · have hdeg : Finset.univ.val.map (fun v : Fin 4 =>
        (gsep.neighborFinset v).card) ≠ Finset.univ.val.map
        (fun v : Fin 4 => (hsep.neighborFinset v).card) := by
      decide
    have h1 : wlDistinguishesAt gsep hsep init init 1 := by
      intro heq
      have hmap := congrArg (Multiset.map fun c : WLColor ℕ 1 => c.2.card)
        heq
      have eG : Multiset.map (fun c : WLColor ℕ 1 => c.2.card)
          (wlColors gsep init 1) =
          Finset.univ.val.map fun v : Fin 4 =>
            (gsep.neighborFinset v).card := by
        simp only [wlColors, Multiset.map_map]
        apply Multiset.map_congr rfl
        intro v _
        simp only [Function.comp_apply, wlColor, nodeFeatures, Layer.step,
          neighborFeatures, id_eq, WLColor]
        simp only [Multiset.card_map]
        rfl
      have eH : Multiset.map (fun c : WLColor ℕ 1 => c.2.card)
          (wlColors hsep init 1) =
          Finset.univ.val.map fun v : Fin 4 =>
            (hsep.neighborFinset v).card := by
        simp only [wlColors, Multiset.map_map]
        apply Multiset.map_congr rfl
        intro v _
        simp only [Function.comp_apply, wlColor, nodeFeatures, Layer.step,
          neighborFeatures, id_eq, WLColor]
        simp only [Multiset.card_map]
        rfl
      rw [eG, eH] at hmap
      exact hdeg hmap
    intro depth hdepth
    exact wlDistinguishesAt_mono gsep hsep _ _ hdepth h1
  · let F : ℕ → Type u := fun _ => ULift.{u, 0} ℝ
    let f : ULift.{u, 0} ℝ → ULift.{u, 0} ℝ := fun a => ⟨a.down⟩
    let combine : ULift.{u, 0} ℝ → ULift.{u, 0} ℝ → ULift.{u, 0} ℝ :=
      fun _ e => e
    let layers : (k : ℕ) → Layer (F k) (F (k + 1)) :=
      fun _ => meanLayer f combine
    let φ0 : ℕ → F 0 := fun n => ⟨(n : ℝ)⟩
    refine ⟨F, layers, φ0, ULift ℝ, fun M => ⟨(M.map ULift.down).sum⟩, ?_, ?_⟩
    · exact fun _ => isDistributionInvariant_meanLayer f combine
    · have i0 : init 0 = 0 := rfl
      have i1 : init 1 = 0 := rfl
      have i2 : init 2 = 1 := rfl
      have i3 : init 3 = 1 := rfl
      have eG0 : ((nodeFeatures gsep layers (φ0 ∘ init) 1) 0).down = 1 := by
        have hN : (gsep.neighborFinset 0).val = ({2} : Multiset (Fin 4)) := by
          decide
        change (meanAgg f ((gsep.neighborFinset 0).val.map (φ0 ∘ init))).down
          = 1
        rw [hN, down_meanAgg]
        simp only [meanAgg, Multiset.map_singleton, Multiset.card_singleton,
          Function.comp_apply, f, φ0, i2, Nat.cast_one, Multiset.sum_singleton,
          smul_eq_mul]
        norm_num
      have eG1 : ((nodeFeatures gsep layers (φ0 ∘ init) 1) 1).down = 1 := by
        have hN : (gsep.neighborFinset 1).val = ({3} : Multiset (Fin 4)) := by
          decide
        change (meanAgg f ((gsep.neighborFinset 1).val.map (φ0 ∘ init))).down
          = 1
        rw [hN, down_meanAgg]
        simp only [meanAgg, Multiset.map_singleton, Multiset.card_singleton,
          Function.comp_apply, f, φ0, i3, Nat.cast_one, Multiset.sum_singleton,
          smul_eq_mul]
        norm_num
      have eG2 : ((nodeFeatures gsep layers (φ0 ∘ init) 1) 2).down = 1 / 2 := by
        have hN : (gsep.neighborFinset 2).val = 0 ::ₘ ({3} : Multiset (Fin 4)) := by
          decide
        change (meanAgg f ((gsep.neighborFinset 2).val.map (φ0 ∘ init))).down
          = 1 / 2
        rw [hN, down_meanAgg]
        simp only [meanAgg, Multiset.map_cons, Multiset.map_singleton,
          Multiset.card_cons, Multiset.card_singleton, Function.comp_apply, f,
          φ0, i0, i3, Nat.cast_zero, Nat.cast_one, Multiset.sum_cons,
          Multiset.sum_singleton, smul_eq_mul]
        norm_num
      have eG3 : ((nodeFeatures gsep layers (φ0 ∘ init) 1) 3).down = 1 / 2 := by
        have hN : (gsep.neighborFinset 3).val = 2 ::ₘ ({1} : Multiset (Fin 4)) := by
          decide
        change (meanAgg f ((gsep.neighborFinset 3).val.map (φ0 ∘ init))).down
          = 1 / 2
        rw [hN, down_meanAgg]
        simp only [meanAgg, Multiset.map_cons, Multiset.map_singleton,
          Multiset.card_cons, Multiset.card_singleton, Function.comp_apply, f,
          φ0, i2, i1, Nat.cast_zero, Nat.cast_one, Multiset.sum_cons,
          Multiset.sum_singleton, smul_eq_mul]
        norm_num
      have eH0 : ((nodeFeatures hsep layers (φ0 ∘ init) 1) 0).down = 1 := by
        have hN : (hsep.neighborFinset 0).val = 2 ::ₘ ({3} : Multiset (Fin 4)) := by
          decide
        change (meanAgg f ((hsep.neighborFinset 0).val.map (φ0 ∘ init))).down
          = 1
        rw [hN, down_meanAgg]
        simp only [meanAgg, Multiset.map_cons, Multiset.map_singleton,
          Multiset.card_cons, Multiset.card_singleton, Function.comp_apply, f,
          φ0, i2, i3, Nat.cast_one, Multiset.sum_cons, Multiset.sum_singleton,
          smul_eq_mul]
        norm_num
      have eH1 : ((nodeFeatures hsep layers (φ0 ∘ init) 1) 1).down = 1 := by
        have hN : (hsep.neighborFinset 1).val = 2 ::ₘ ({3} : Multiset (Fin 4)) := by
          decide
        change (meanAgg f ((hsep.neighborFinset 1).val.map (φ0 ∘ init))).down
          = 1
        rw [hN, down_meanAgg]
        simp only [meanAgg, Multiset.map_cons, Multiset.map_singleton,
          Multiset.card_cons, Multiset.card_singleton, Function.comp_apply, f,
          φ0, i2, i3, Nat.cast_one, Multiset.sum_cons, Multiset.sum_singleton,
          smul_eq_mul]
        norm_num
      have eH2 : ((nodeFeatures hsep layers (φ0 ∘ init) 1) 2).down = 1 / 3 := by
        have hN : (hsep.neighborFinset 2).val =
            0 ::ₘ 1 ::ₘ ({3} : Multiset (Fin 4)) := by
          decide
        change (meanAgg f ((hsep.neighborFinset 2).val.map (φ0 ∘ init))).down
          = 1 / 3
        rw [hN, down_meanAgg]
        simp only [meanAgg, Multiset.map_cons, Multiset.map_singleton,
          Multiset.card_cons, Multiset.card_singleton, Function.comp_apply, f,
          φ0, i0, i1, i3, Nat.cast_zero, Nat.cast_one, Multiset.sum_cons,
          Multiset.sum_singleton, smul_eq_mul]
        norm_num
      have eH3 : ((nodeFeatures hsep layers (φ0 ∘ init) 1) 3).down = 1 / 3 := by
        have hN : (hsep.neighborFinset 3).val =
            0 ::ₘ 1 ::ₘ ({2} : Multiset (Fin 4)) := by
          decide
        change (meanAgg f ((hsep.neighborFinset 3).val.map (φ0 ∘ init))).down
          = 1 / 3
        rw [hN, down_meanAgg]
        simp only [meanAgg, Multiset.map_cons, Multiset.map_singleton,
          Multiset.card_cons, Multiset.card_singleton, Function.comp_apply, f,
          φ0, i0, i1, i2, Nat.cast_zero, Nat.cast_one, Multiset.sum_cons,
          Multiset.sum_singleton, smul_eq_mul]
        norm_num
      have huniv : (Finset.univ.val : Multiset (Fin 4)) =
          0 ::ₘ 1 ::ₘ 2 ::ₘ ({3} : Multiset (Fin 4)) := by
        decide
      intro heq
      have hdown := congrArg ULift.down heq
      simp only [graphEmbedding, ULift.down_up, huniv, Multiset.map_cons,
        Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton] at hdown
      rw [eG0, eG1, eG2, eG3, eH0, eH1, eH2, eH3] at hdown
      norm_num at hdown
  · intro F layers hinv φ0 depth readout
    have hinv' : ∀ k < depth, IsSupportInvariant (layers k) := by
      intro k _
      exact hinv k
    apply graphEmbedding_eq_of_isCommonSupportEquitable _ _ _ _ hinv' _ _ _
      init init
    refine ⟨rfl, ?_, ?_⟩
    · intro v w h
      exact h
    · have hdec : ∀ v w : Fin 4, init v = init w →
          (neighborFeatures gsep init v).toFinset =
            (neighborFeatures hsep init w).toFinset := by
        decide
      intro v w hvw
      rw [SameSupport_iff_toFinset_eq]
      exact hdec v w hvw

end CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
