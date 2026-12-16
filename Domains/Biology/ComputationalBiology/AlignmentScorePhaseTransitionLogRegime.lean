/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.AlignmentScorePhaseTransitionTendstoGlobalScoreDiv
-- The proof reuses lemmas proved privately there: the score bounds, superadditivity,
-- measurability and McDiarmid's bound for the global score.
import all Domains.Biology.ComputationalBiology.AlignmentScorePhaseTransitionTendstoGlobalScoreDiv
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Moments.SubGaussian

/-!
# The logarithmic regime for local alignment scores

Arratia and Waterman (1994, Lemma 2): for i.i.d. letters from a countable alphabet with
measurable singletons, under a probability measure, and finite penalties `0 ≤ μ`, `0 ≤ δ`, if the
growth constant `a(μ, δ)` of the global score `S_t` is negative, then for every `ε > 0`,
`P((1 - ε) b < M_n / log n < (2 + ε) b) → 1`, where `M_n` is the local score,
`b = max_{q ≥ 0} q / r(q)` and `r` is the rate function of `S_k`.

This file defines the local score `localScore`, its value `M` at an outcome, the rate function
`rate` and the logarithmic coefficient `logCoeff`, in the namespace of the alignment model of
`Domains.Biology.ComputationalBiology.AlignmentScorePhaseTransitionTendstoGlobalScoreDiv`.

## Main results

* `tendsto_prob_localScore_log_window`: the logarithmic regime.

## Proof outline

The proof follows Arratia and Waterman's proof of Lemma 2 (pp. 206–209). Write `a = a(μ, δ) < 0`
and `c = a² / (1 + μ)²`.

* McDiarmid's inequality and `E S_k ≤ a k` give `P(S_k ≥ 0) ≤ exp (-c k)`, and the event that all
  `2 k` letters equal one atom of their law gives `P(S_k ≥ q k) > 0` for `q ≤ 1`. So `c ≤ r(q)`
  for `0 ≤ q ≤ 1`, `b` is a positive real number, and `q ≤ b r(q)` for `0 < q ≤ 1`. The paper
  derives `r(q) > 0` for `q ≥ 0` from its Theorem 2, proved with the Azuma–Hoeffding inequality
  (p. 205).
* Lower bound, for `0 < ε < 1`, with the paper's independent diagonal blocks of letters (p. 207).
  Choose `0 < q ≤ 1` with `q / r(q) > (1 - ε / 2) b`, then `r' > r(q)` with `(1 - ε) b r' < q` and
  a length `k` with `P(S_k ≥ q k) > exp (-r' k)`. Superadditivity and the independence of
  consecutive blocks give `P(S_{m k} ≥ q m k) ≥ P(S_k ≥ q k) ^ m`. With
  `m = ⌊(1 - ε) b log n / (q k)⌋ + 1`, the `⌊n / (m k)⌋` disjoint diagonal blocks of length `m k`
  are independent, so all of them score below `q m k > (1 - ε) b log n` with probability at most
  `exp (-⌊n / (m k)⌋ P(S_{m k} ≥ q m k))`, which tends to `0`.
* Upper bound, with the paper's symmetry step on the same two regions, followed by a union bound
  over pairs of regions as in (13) (p. 208). The regions `(A₁ … A_i, B₁ … B_j)` and
  `(A_{i+1} … A_{i+j}, B_{j+1} … B_{j+i})` are independent, their scores have the same law (the
  score is symmetric in its two words), and together they make up the global window of length
  `i + j`, so `P(S(I, J) ≥ s)² ≤ P(S_{i+j} ≥ 2 s) ≤ exp (-(i + j) r(2 s / (i + j)))`. With
  `r(q) ≥ θ q / b + (1 - θ) c` for `θ = (2 + ε / 2) / (2 + ε)`, a pair of regions scores at least
  `(2 + ε) b log n` with probability at most `n ^ (-(2 + ε / 2))` times a factor geometric in
  their lengths, and a union bound over the `n²` pairs of starting points gives
  `P(M_n ≥ (2 + ε) b log n) = O(n ^ (-ε / 2))`.

The proof departs from the paper's in two places. The upper bound is a single union bound, whose
weights, geometric in the lengths of the regions, come from McDiarmid's bound `c ≤ r(q)`; the paper
splits (13) into regions with `i + j ≤ 2 C log n` and longer ones, with `C = 5 / r(0)`. The lower
bound takes its block length `k` from the infimum that defines `r` and lengthens the blocks by
superadditivity; the paper takes `k = ⌊(1 - ε) b log n / q⌋` and uses the limit in (7).

## References

* [R. Arratia and M. S. Waterman, *A phase transition for the score in matching random sequences
  allowing deletions* (Lemma 2 and its proof, equations (7)–(13), pp. 205–209)][arratia1994phase]
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)

section Score

variable {α : Type*}

/-- **Local score.** `M_n`, the best optimal score over pairs of nonempty contiguous regions
`X_{i+1} … X_{i+l}` and `Y_{j+1} … Y_{j+l'}` of the first `n` letters: `1 ≤ l`, `i + l ≤ n`,
`1 ≤ l'` and `j + l' ≤ n`, as in equations (1)–(2) (pp. 203–204, `1 ≤ g + 1 ≤ g + i ≤ n` and
`1 ≤ h + 1 ≤ h + j ≤ n`). The paper defines `M_n` for `n ≥ 1`; for `n = 0` there is no such pair
and `M_0` is `sSup ∅ = 0`, Lean's value for an empty supremum. The theorems below are limits as
`n → ∞`, which that value does not affect. `Cslib.Algorithms.Lean.localScore` is the
integer-valued counterpart over pairs of infixes, but it admits empty infixes, so it is never
below `0`, the score of two empty words. -/
noncomputable def localScore (μ δ : ℝ) (X Y : ℕ → α) (n : ℕ) : ℝ :=
  sSup ((fun c : ℕ × ℕ × ℕ × ℕ => optScore μ δ (window X c.1 c.2.1) (window Y c.2.2.1 c.2.2.2)) ''
    {c | 0 < c.2.1 ∧ c.1 + c.2.1 ≤ n ∧ 0 < c.2.2.2 ∧ c.2.2.1 + c.2.2.2 ≤ n})

end Score

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- The local score `M_n(ω)` of the letters at the outcome `ω`. -/
noncomputable def M (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  localScore μ δ (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) n

/-- **Rate function.** `r(q) = inf_{k ≥ 1} -(1/k) log P(S_k ≥ q k)` (equation (7)), used for
`q ≤ 1`, of either sign, with `P(S_k ≥ q k)` read as `P.real` of the set of outcomes where
`S_k ≥ q k`. For i.i.d. letters from a countable alphabet with measurable singletons, under a
probability measure, these sets are events, and every probability in it is at least
`P(A₁ = B₁) ^ k > 0`: when all `k` letter pairs `(A_i, B_i)` agree, `S_k = k ≥ q k`. For `q > 1`
and `μ, δ ≥ 0` they vanish (`S_k ≤ k`), and `Real.log 0 = 0` makes `rate` `0` there instead of the
source's `∞`. -/
noncomputable def rate (P : Measure Ω) (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) (q : ℝ) : ℝ :=
  ⨅ k : ℕ, -Real.log (P.real {ω | q * (k + 1) ≤ globalScore μ δ Z (k + 1) ω}) / (k + 1)

/-- **Logarithmic coefficient.** `b = max_{q ≥ 0} q / r(q)` (equation (8)), the supremum over
`0 < q ≤ 1` (larger `q` have `r(q) = ∞`). With Lean's `x / 0 = 0`, a `q` with `r(q) = 0`
contributes `0`; when `a(μ, δ) < 0`, as in the logarithmic regime, `r(q) > 0` for these `q`
(Theorem 2). -/
noncomputable def logCoeff (P : Measure Ω) (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) : ℝ :=
  sSup ((fun q => q / rate P μ δ Z q) '' Set.Ioc 0 1)

/-! ### Symmetry and the diagonal alignment -/

/-- Swapping the two words of an alignment gives an alignment. -/
private lemma isAlignment_image_swap (a b : ℕ) (A : Finset (ℕ × ℕ))
    (hA : IsAlignment a b A) : IsAlignment b a (A.image Prod.swap) := by
  constructor
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hA.1 y hy).2, (hA.1 y hy).1⟩
  · intro x hx y hy hne
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    have hxy : x' ≠ y' := fun h => hne (h ▸ rfl)
    rcases hA.2 x' hx' y' hy' hxy with h | h
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr ⟨h.2, h.1⟩

private lemma alignScore_image_swap {β : Type*} (μ δ : ℝ) (I J : List β)
    (A : Finset (ℕ × ℕ)) : alignScore μ δ J I (A.image Prod.swap) = alignScore μ δ I J A := by
  classical
  have hsum : ∀ x ∈ A, (if J[x.swap.1]? = I[x.swap.2]? then (1 : ℝ) else -μ) =
      if I[x.1]? = J[x.2]? then (1 : ℝ) else -μ := by
    intro x _
    simp only [Prod.fst_swap, Prod.snd_swap]
    by_cases h : I[x.1]? = J[x.2]?
    · simp [h]
    · simp [h, Ne.symm h]
  rw [alignScore_sum, alignScore_sum, Finset.sum_image (fun x _ y _ h => Prod.swap_injective h),
    Finset.sum_congr rfl hsum, Finset.card_image_of_injective _ Prod.swap_injective,
    Nat.add_comm J.length]

/-- The optimal score does not depend on the order of the two words. -/
private lemma optScore_comm {β : Type*} (μ δ : ℝ) (I J : List β) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) :
    optScore μ δ I J = optScore μ δ J I := by
  classical
  have key (U V : List β) : optScore μ δ U V ≤ optScore μ δ V U := by
    refine csSup_le ⟨_, Set.mem_image_of_mem _
      (show IsAlignment U.length V.length ∅ by simp [IsAlignment])⟩ ?_
    rintro _ ⟨A, hA, rfl⟩
    rw [← alignScore_image_swap μ δ U V A]
    exact le_csSup (score_bddAbove μ δ V U hμ hδ)
      (Set.mem_image_of_mem _ (isAlignment_image_swap _ _ A hA))
  exact le_antisymm (key I J) (key J I)

/-- A word aligned with itself along the diagonal scores its length. -/
private lemma length_le_optScore_self {β : Type*} (μ δ : ℝ) (I : List β) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) : (I.length : ℝ) ≤ optScore μ δ I I := by
  classical
  have hinj : Function.Injective fun i : ℕ => (i, i) := fun i j h => congrArg Prod.fst h
  have hD : IsAlignment I.length I.length ((Finset.range I.length).image fun i => (i, i)) := by
    constructor
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨Finset.mem_range.mp hi, Finset.mem_range.mp hi⟩
    · intro x hx y hy hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      rcases lt_or_gt_of_ne (fun h : i = j => hne (h ▸ rfl)) with h | h
      · exact Or.inl ⟨h, h⟩
      · exact Or.inr ⟨h, h⟩
  have hval : alignScore μ δ I I ((Finset.range I.length).image fun i => (i, i)) =
      I.length := by
    rw [alignScore_sum, Finset.sum_image (fun x _ y _ h => hinj h),
      Finset.card_image_of_injective _ hinj]
    simp [two_mul]
  calc (I.length : ℝ) = alignScore μ δ I I _ := hval.symm
    _ ≤ optScore μ δ I I := le_csSup (score_bddAbove μ δ I I hμ hδ) (Set.mem_image_of_mem _ hD)

/-! ### Letters at given positions -/

/-- The letters `Z (Sum.map Nat.succ Nat.succ (f k))`: the family `f` lists positions counted from
`0` in the two sequences, whose letters are indexed from `1`. -/
private def letters {ι : Type*} (Z : ℕ ⊕ ℕ → Ω → α) (f : ι → ℕ ⊕ ℕ) (ω : Ω) : ι → α :=
  fun k => Z (Sum.map Nat.succ Nat.succ (f k)) ω

/-- The optimal score of the two words read off a family of letters indexed by `Fin i ⊕ Fin j`. -/
private noncomputable def pairScore (μ δ : ℝ) {i j : ℕ} (x : Fin i ⊕ Fin j → α) : ℝ :=
  optScore μ δ (List.ofFn fun k => x (Sum.inl k)) (List.ofFn fun k => x (Sum.inr k))

/-- The positions of the regions `g + 1, …, g + i` and `h + 1, …, h + j` of the two sequences. -/
private def winIdx (g i h j : ℕ) : Fin i ⊕ Fin j → ℕ ⊕ ℕ :=
  Sum.map (fun k => g + k) (fun k => h + k)

/-- The positions of the region `h + 1, …, h + i` of the second sequence, then of the region
`g + 1, …, g + j` of the first. -/
private def swapIdx (g i h j : ℕ) : Fin i ⊕ Fin j → ℕ ⊕ ℕ :=
  Sum.elim (fun k => Sum.inr (h + k)) (fun k => Sum.inl (g + k))

/-- The optimal score of the regions `X_{g+1} … X_{g+i}` and `Y_{h+1} … Y_{h+j}`. -/
private noncomputable def winScore (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) (g i h j : ℕ) (ω : Ω) : ℝ :=
  optScore μ δ (window (fun t => Z (Sum.inl t) ω) g i) (window (fun t => Z (Sum.inr t) ω) h j)

/-- The positions of the regions `g + 1, …, g + i` and `h + 1, …, h + j`, as a set. -/
private def idxBox (g i h j : ℕ) : Set (ℕ ⊕ ℕ) :=
  {x | Sum.elim (fun k => g ≤ k ∧ k < g + i) (fun k => h ≤ k ∧ k < h + j) x}

/-- The σ-algebra generated by the letters at the positions in `S`. -/
private abbrev boxSigma (Z : ℕ ⊕ ℕ → Ω → α) (S : Set (ℕ ⊕ ℕ)) : MeasurableSpace Ω :=
  ⨆ a ∈ S, MeasurableSpace.comap (Z (Sum.map Nat.succ Nat.succ a)) ‹MeasurableSpace α›

private lemma winIdx_injective (g i h j : ℕ) : Function.Injective (winIdx g i h j) :=
  Sum.map_injective.mpr ⟨fun a b hab => Fin.ext (by simpa using hab),
    fun a b hab => Fin.ext (by simpa using hab)⟩

private lemma swapIdx_injective (g i h j : ℕ) : Function.Injective (swapIdx g i h j) :=
  Function.Injective.sumElim (fun a b hab => Fin.ext (by simpa using hab))
    (fun a b hab => Fin.ext (by simpa using hab)) (fun _ _ => Sum.inr_ne_inl)

private lemma window_eq_ofFn {β : Type*} (X : ℕ → β) (g i : ℕ) :
    window X g i = List.ofFn fun k : Fin i => X (g + k + 1) := by
  apply List.ext_getElem (by simp [window])
  intro k hk hk'
  simp only [window, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  congr 1
  omega

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma winScore_eq (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) (g i h j : ℕ) (ω : Ω) :
    winScore μ δ Z g i h j ω = pairScore μ δ (letters Z (winIdx g i h j) ω) := by
  simp only [winScore, pairScore, letters, winIdx, window_eq_ofFn, Sum.map_inl, Sum.map_inr]

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma winScore_swap_eq (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (Z : ℕ ⊕ ℕ → Ω → α)
    (g i h j : ℕ) (ω : Ω) :
    winScore μ δ Z g j h i ω = pairScore μ δ (letters Z (swapIdx g i h j) ω) := by
  rw [winScore, optScore_comm μ δ _ _ hμ hδ]
  simp only [pairScore, letters, swapIdx, window_eq_ofFn, Sum.elim_inl, Sum.elim_inr,
    Sum.map_inl, Sum.map_inr]

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma winScore_append_le (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (Z : ℕ ⊕ ℕ → Ω → α)
    (g i i' h j j' : ℕ) (ω : Ω) :
    winScore μ δ Z g i h j ω + winScore μ δ Z (g + i) i' (h + j) j' ω ≤
      winScore μ δ Z g (i + i') h (j + j') ω := by
  simp only [winScore, window_append]
  exact optScore_append μ δ _ _ _ _ hμ hδ

private lemma letters_measurable {ι : Type*} (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α)
    (hZ : IIDLetters P Z) (f : ι → ℕ ⊕ ℕ) : Measurable (letters Z f) :=
  measurable_pi_iff.mpr fun k => hZ.measurable (f k)

omit [MeasurableSpace Ω] in
private lemma letters_measurable_boxSigma {ι : Type*} (Z : ℕ ⊕ ℕ → Ω → α) (f : ι → ℕ ⊕ ℕ)
    (S : Set (ℕ ⊕ ℕ)) (hf : ∀ k, f k ∈ S) : Measurable[boxSigma Z S] (letters Z f) :=
  @Measurable.of_eval Ω ι (fun _ => α) (boxSigma Z S) _ (letters Z f) fun k =>
    (comap_measurable (Z (Sum.map Nat.succ Nat.succ (f k)))).mono
      (le_iSup₂ (f := fun a (_ : a ∈ S) =>
        MeasurableSpace.comap (Z (Sum.map Nat.succ Nat.succ a)) ‹MeasurableSpace α›)
        (f k) (hf k)) le_rfl

omit [MeasurableSpace Ω] in
private lemma measurableSet_letters_preimage {ι : Type*} [Countable α]
    [MeasurableSingletonClass α] [Finite ι] (Z : ℕ ⊕ ℕ → Ω → α) (f : ι → ℕ ⊕ ℕ)
    (S : Set (ℕ ⊕ ℕ)) (hf : ∀ k, f k ∈ S) (E : Set (ι → α)) :
    MeasurableSet[boxSigma Z S] (letters Z f ⁻¹' E) :=
  letters_measurable_boxSigma Z f S hf E.to_countable.measurableSet

/-- Events determined by the letters at disjoint sets of positions are independent. -/
private lemma measureReal_inter_eq (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z)
    {S T : Set (ℕ ⊕ ℕ)} (hST : Disjoint S T) {E F : Set Ω} (hE : MeasurableSet[boxSigma Z S] E)
    (hF : MeasurableSet[boxSigma Z T] F) : P.real (E ∩ F) = P.real E * P.real F := by
  have h := indep_iSup_of_disjoint (fun a => (hZ.measurable a).comap_le) hZ.indep.iIndep hST
  have h' := (Indep_iff _ _ P).mp h E F hE hF
  simp only [measureReal_def, h', ENNReal.toReal_mul]

/-- The letters at distinct positions are i.i.d. with the law of the first letter. -/
private lemma letters_law {ι : Type*} [Fintype ι] (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α)
    (hZ : IIDLetters P Z) (f : ι → ℕ ⊕ ℕ) (hf : Function.Injective f) :
    P.map (letters Z f) = Measure.pi fun _ : ι => P.map (Z (Sum.inl 1)) := by
  have hmeas (k : ι) : AEMeasurable (Z (Sum.map Nat.succ Nat.succ (f k))) P :=
    (hZ.measurable (f k)).aemeasurable
  refine ((hZ.indep.precomp hf).map_fun_eq_pi_map hmeas).trans ?_
  congr 1
  funext k
  exact (hZ.identDistrib (f k)).map_eq

private lemma measureReal_letters_preimage {ι : Type*} [Countable α] [MeasurableSingletonClass α]
    [Fintype ι] (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (f : ι → ℕ ⊕ ℕ)
    (hf : Function.Injective f) (E : Set (ι → α)) :
    P.real (letters Z f ⁻¹' E) = (Measure.pi fun _ : ι => P.map (Z (Sum.inl 1))).real E := by
  rw [← letters_law P Z hZ f hf,
    map_measureReal_apply (letters_measurable P Z hZ f) E.to_countable.measurableSet]

/-- The law of the score of two regions depends only on their lengths. -/
private lemma measureReal_winScore [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (g i h j : ℕ) (E : Set ℝ) :
    P.real {ω | winScore μ δ Z g i h j ω ∈ E} = P.real {ω | winScore μ δ Z 0 i 0 j ω ∈ E} := by
  have key (g h : ℕ) : {ω | winScore μ δ Z g i h j ω ∈ E} =
      letters Z (winIdx g i h j) ⁻¹' {x | pairScore μ δ x ∈ E} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, winScore_eq]
  rw [key, key, measureReal_letters_preimage P Z hZ _ (winIdx_injective g i h j),
    measureReal_letters_preimage P Z hZ _ (winIdx_injective 0 i 0 j)]

/-- The law of the score of two regions does not change when their lengths are swapped. -/
private lemma measureReal_winScore_swap [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (g i h j : ℕ) (E : Set ℝ) :
    P.real {ω | winScore μ δ Z g j h i ω ∈ E} = P.real {ω | winScore μ δ Z 0 i 0 j ω ∈ E} := by
  have h1 : {ω | winScore μ δ Z g j h i ω ∈ E} =
      letters Z (swapIdx g i h j) ⁻¹' {x | pairScore μ δ x ∈ E} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, winScore_swap_eq μ δ hμ hδ]
  have h2 : {ω | winScore μ δ Z 0 i 0 j ω ∈ E} =
      letters Z (winIdx 0 i 0 j) ⁻¹' {x | pairScore μ δ x ∈ E} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, winScore_eq]
  rw [h1, h2, measureReal_letters_preimage P Z hZ _ (swapIdx_injective g i h j),
    measureReal_letters_preimage P Z hZ _ (winIdx_injective 0 i 0 j)]

omit [MeasurableSpace Ω] in
/-- The score of two regions is an event of the σ-algebra of their letters. -/
private lemma measurableSet_winScore [Countable α] [MeasurableSingletonClass α] (μ δ : ℝ)
    (Z : ℕ ⊕ ℕ → Ω → α) (g i h j : ℕ) (E : Set ℝ) (S : Set (ℕ ⊕ ℕ))
    (hS : idxBox g i h j ⊆ S) :
    MeasurableSet[boxSigma Z S] {ω | winScore μ δ Z g i h j ω ∈ E} := by
  have key : {ω | winScore μ δ Z g i h j ω ∈ E} =
      letters Z (winIdx g i h j) ⁻¹' {x | pairScore μ δ x ∈ E} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, winScore_eq]
  rw [key]
  refine measurableSet_letters_preimage Z _ S (fun k => hS ?_) _
  cases k <;> simp [winIdx, idxBox]

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma globalScore_eq_pairScore (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    globalScore μ δ Z n ω = pairScore μ δ (letters Z (winIdx 0 n 0 n) ω) :=
  winScore_eq μ δ Z 0 n 0 n ω

private lemma globalScore_measurable [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (n : ℕ) :
    Measurable (globalScore μ δ Z n) :=
  blockScore_measurable P Z hZ μ δ 0 n

/-! ### Concentration of the global score -/

open scoped NNReal in
/-- McDiarmid's upper tail for the global score. -/
private lemma globalScore_tail [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    P.real {ω | t ≤ globalScore μ δ Z n ω - ∫ η, globalScore μ δ Z n η ∂P} ≤
      Real.exp (-t ^ 2 / (n * (1 + μ) ^ 2)) := by
  have h := (globalScore_subgaussian P Z hZ μ δ hμ hδ n).measure_ge_le ht
  have hden : 2 * (((n + n : ℝ≥0) * (1 + μ).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ) =
      (n : ℝ) * (1 + μ) ^ 2 := by
    push_cast
    rw [Real.coe_toNNReal (1 + μ) (by linarith)]
    ring
  rwa [hden] at h

/-! ### The rate function in the logarithmic regime -/

omit [MeasurableSpace α] in
private lemma growthConst_bddAbove (P : Measure Ω) (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α)
    (ha : growthConst P μ δ Z < 0) :
    BddAbove (Set.range fun t : ℕ => (∫ ω, globalScore μ δ Z (t + 1) ω ∂P) / (t + 1)) := by
  by_contra h
  have h0 : growthConst P μ δ Z = 0 := Real.iSup_of_not_bddAbove h
  linarith

omit [MeasurableSpace α] in
private lemma integral_globalScore_le (P : Measure Ω) (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α)
    (ha : growthConst P μ δ Z < 0) (k : ℕ) :
    ∫ ω, globalScore μ δ Z (k + 1) ω ∂P ≤ growthConst P μ δ Z * (k + 1) := by
  have h : (∫ ω, globalScore μ δ Z (k + 1) ω ∂P) / (k + 1) ≤ growthConst P μ δ Z :=
    le_ciSup (growthConst_bddAbove P μ δ Z ha) k
  rwa [div_le_iff₀ (by positivity)] at h

omit [MeasurableSpace α] in
private lemma growthConst_sq_div_pos (P : Measure Ω) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (Z : ℕ ⊕ ℕ → Ω → α) (ha : growthConst P μ δ Z < 0) :
    0 < growthConst P μ δ Z ^ 2 / (1 + μ) ^ 2 := by
  have h : 0 < growthConst P μ δ Z ^ 2 := by nlinarith
  positivity

/-- `P(S_{k+1} ≥ q (k + 1)) ≤ exp (-(a² / (1 + μ)²) (k + 1))` for `q ≥ 0`, by McDiarmid. -/
private lemma prob_globalScore_ge_le [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (ha : growthConst P μ δ Z < 0) (q : ℝ) (hq : 0 ≤ q) (k : ℕ) :
    P.real {ω | q * (k + 1) ≤ globalScore μ δ Z (k + 1) ω} ≤
      Real.exp (-(growthConst P μ δ Z ^ 2 / (1 + μ) ^ 2 * (k + 1))) := by
  have hE := integral_globalScore_le P μ δ Z ha k
  have hk : (0 : ℝ) < k + 1 := by positivity
  have ht : 0 ≤ -growthConst P μ δ Z * (k + 1) := mul_nonneg (by linarith) hk.le
  have htail := globalScore_tail P Z hZ μ δ hμ hδ (k + 1) _ ht
  refine (measureReal_mono ?_).trans (htail.trans_eq ?_)
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have : 0 ≤ q * (k + 1) := by positivity
    linarith
  · congr 1
    push_cast
    have h1 : (1 + μ) ^ 2 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 1 ≠ 0 := hk.ne'
    field_simp

/-- `P(S_n ≥ q n) > 0` for `q ≤ 1`: all `2 n` letters may equal one atom of their law. -/
private lemma prob_globalScore_pos [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (q : ℝ) (hq : q ≤ 1) (n : ℕ) :
    0 < P.real {ω | q * n ≤ globalScore μ δ Z n ω} := by
  let ν := P.map (Z (Sum.inl 1))
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (Z (Sum.inl 1)) P from
      (hZ.measurable (Sum.inl 0)).aemeasurable)).mpr inferInstance
  obtain ⟨x₀, hx₀⟩ : ∃ x, 0 < ν {x} :=
    exists_measure_pos_of_not_measure_iUnion_null (by simp [Set.iUnion_of_singleton])
  have hsub : letters Z (winIdx 0 n 0 n) ⁻¹' {fun _ => x₀} ⊆
      {ω | q * n ≤ globalScore μ δ Z n ω} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp only [Set.mem_ofPred_eq, globalScore_eq_pairScore, hω, pairScore]
    have h := length_le_optScore_self μ δ (List.ofFn fun _ : Fin n => x₀) hμ hδ
    rw [List.length_ofFn] at h
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  refine lt_of_lt_of_le ?_ (measureReal_mono hsub)
  rw [measureReal_letters_preimage P Z hZ _ (winIdx_injective 0 n 0 n), measureReal_def]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [← Set.univ_pi_singleton, Measure.pi_pi]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => hx₀.ne'

omit [MeasurableSpace α] in
private lemma rate_term_nonneg (P : Measure Ω) [IsProbabilityMeasure P] (μ δ : ℝ)
    (Z : ℕ ⊕ ℕ → Ω → α) (q : ℝ) (k : ℕ) :
    0 ≤ -Real.log (P.real {ω | q * (k + 1) ≤ globalScore μ δ Z (k + 1) ω}) / (k + 1) :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg measureReal_le_one))
    (by positivity)

omit [MeasurableSpace α] in
private lemma rate_bddBelow (P : Measure Ω) [IsProbabilityMeasure P] (μ δ : ℝ)
    (Z : ℕ ⊕ ℕ → Ω → α) (q : ℝ) :
    BddBelow (Set.range fun k : ℕ =>
      -Real.log (P.real {ω | q * (k + 1) ≤ globalScore μ δ Z (k + 1) ω}) / (k + 1)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact rate_term_nonneg P μ δ Z q k⟩

omit [MeasurableSpace α] in
/-- `P(S_{k+1} ≥ q (k + 1)) ≤ exp (-(k + 1) r(q))`, from the definition of `r` as an infimum. -/
private lemma prob_le_exp_rate (P : Measure Ω) [IsProbabilityMeasure P] (μ δ : ℝ)
    (Z : ℕ ⊕ ℕ → Ω → α) (q : ℝ) (k : ℕ) :
    P.real {ω | q * (k + 1) ≤ globalScore μ δ Z (k + 1) ω} ≤
      Real.exp (-((k + 1) * rate P μ δ Z q)) := by
  have h : rate P μ δ Z q ≤
      -Real.log (P.real {ω | q * (k + 1) ≤ globalScore μ δ Z (k + 1) ω}) / (k + 1) :=
    ciInf_le (rate_bddBelow P μ δ Z q) k
  rcases (measureReal_nonneg (μ := P)
    (s := {ω | q * (k + 1) ≤ globalScore μ δ Z (k + 1) ω})).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact (Real.exp_pos _).le
  · rw [← Real.exp_log hpos, Real.exp_le_exp]
    rw [le_div_iff₀ (by positivity)] at h
    linarith

private lemma le_rate [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (ha : growthConst P μ δ Z < 0) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    growthConst P μ δ Z ^ 2 / (1 + μ) ^ 2 ≤ rate P μ δ Z q := by
  refine le_ciInf fun k => ?_
  have hpos := prob_globalScore_pos P Z hZ μ δ hμ hδ q hq1 (k + 1)
  have hle := prob_globalScore_ge_le P Z hZ μ δ hμ hδ ha q hq0 k
  push_cast at hpos
  rw [le_div_iff₀ (by positivity)]
  have hlog := Real.log_le_log hpos hle
  rw [Real.log_exp] at hlog
  linarith

private lemma rate_pos_of_growthConst_neg [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z)
    (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (ha : growthConst P μ δ Z < 0) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : 0 < rate P μ δ Z q :=
  (growthConst_sq_div_pos P μ δ hμ Z ha).trans_le (le_rate P Z hZ μ δ hμ hδ ha q hq0 hq1)

private lemma logCoeff_bddAbove [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (ha : growthConst P μ δ Z < 0) :
    BddAbove ((fun q => q / rate P μ δ Z q) '' Set.Ioc 0 1) := by
  have hc := growthConst_sq_div_pos P μ δ hμ Z ha
  refine ⟨1 / (growthConst P μ δ Z ^ 2 / (1 + μ) ^ 2), ?_⟩
  rintro _ ⟨q, ⟨hq0, hq1⟩, rfl⟩
  have hr := le_rate P Z hZ μ δ hμ hδ ha q hq0.le hq1
  calc q / rate P μ δ Z q ≤ 1 / rate P μ δ Z q :=
        div_le_div_of_nonneg_right hq1 (hc.trans_le hr).le
    _ ≤ 1 / (growthConst P μ δ Z ^ 2 / (1 + μ) ^ 2) := one_div_le_one_div_of_le hc hr

private lemma logCoeff_pos [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (ha : growthConst P μ δ Z < 0) : 0 < logCoeff P μ δ Z := by
  have h : 1 / rate P μ δ Z 1 ≤ logCoeff P μ δ Z :=
    le_csSup (logCoeff_bddAbove P Z hZ μ δ hμ hδ ha)
      (Set.mem_image_of_mem (fun q => q / rate P μ δ Z q) ⟨one_pos, le_rfl⟩)
  exact (one_div_pos.mpr
    (rate_pos_of_growthConst_neg P Z hZ μ δ hμ hδ ha 1 zero_le_one le_rfl)).trans_le h

private lemma le_logCoeff_mul_rate [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (ha : growthConst P μ δ Z < 0) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    q ≤ logCoeff P μ δ Z * rate P μ δ Z q := by
  have h : q / rate P μ δ Z q ≤ logCoeff P μ δ Z :=
    le_csSup (logCoeff_bddAbove P Z hZ μ δ hμ hδ ha)
      (Set.mem_image_of_mem (fun q => q / rate P μ δ Z q) ⟨hq0, hq1⟩)
  rwa [div_le_iff₀ (rate_pos_of_growthConst_neg P Z hZ μ δ hμ hδ ha q hq0.le hq1)] at h

/-! ### Local scores as maxima over windows -/

private lemma windows_finite (n : ℕ) :
    {c : ℕ × ℕ × ℕ × ℕ | 0 < c.2.1 ∧ c.1 + c.2.1 ≤ n ∧ 0 < c.2.2.2 ∧
      c.2.2.1 + c.2.2.2 ≤ n}.Finite := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset ?_
  rintro ⟨g, i, h, j⟩ ⟨-, h2, -, h4⟩
  dsimp only at h2 h4
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma winScore_le_M (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) (n : ℕ) (ω : Ω) (g i h j : ℕ)
    (hc : 0 < i ∧ g + i ≤ n ∧ 0 < j ∧ h + j ≤ n) : winScore μ δ Z g i h j ω ≤ M μ δ Z n ω :=
  le_csSup ((windows_finite n).image _).bddAbove ⟨(g, i, h, j), hc, rfl⟩

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma exists_winScore_eq_M (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
    ∃ g i h j, (0 < i ∧ g + i ≤ n ∧ 0 < j ∧ h + j ≤ n) ∧
      winScore μ δ Z g i h j ω = M μ δ Z n ω := by
  have hne : ((fun c : ℕ × ℕ × ℕ × ℕ =>
      optScore μ δ (window (fun i => Z (Sum.inl i) ω) c.1 c.2.1)
        (window (fun j => Z (Sum.inr j) ω) c.2.2.1 c.2.2.2)) ''
      {c | 0 < c.2.1 ∧ c.1 + c.2.1 ≤ n ∧ 0 < c.2.2.2 ∧ c.2.2.1 + c.2.2.2 ≤ n}).Nonempty :=
    ⟨_, (0, 1, 0, 1), ⟨Nat.one_pos, by omega, Nat.one_pos, by omega⟩, rfl⟩
  obtain ⟨⟨g, i, h, j⟩, hc, he⟩ := hne.csSup_mem ((windows_finite n).image _)
  exact ⟨g, i, h, j, hc, he⟩

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma globalScore_le (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (Z : ℕ ⊕ ℕ → Ω → α) (n : ℕ)
    (ω : Ω) : globalScore μ δ Z n ω ≤ n := by
  have h := (optScore_bounds μ δ (window (fun i => Z (Sum.inl i) ω) 0 n)
    (window (fun j => Z (Sum.inr j) ω) 0 n) hμ hδ).2
  have hl : (window (fun i => Z (Sum.inl i) ω) 0 n).length = n := by simp [window]
  rw [hl] at h
  exact h

/-! ### The upper bound -/

/-- **Square-root bound.** The regions `(A₁ … A_i, B₁ … B_j)` and
`(A_{i+1} … A_{i+j}, B_{j+1} … B_{j+i})` are independent, their scores have the same law, and the
two together make up the global window of length `i + j`, so
`P(S(A₁ … A_i, B₁ … B_j) ≥ s)² ≤ P(S_{i+j} ≥ 2 s)`. -/
private lemma sq_prob_winScore_le [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (i j : ℕ) (s : ℝ) :
    P.real {ω | s ≤ winScore μ δ Z 0 i 0 j ω} ^ 2 ≤
      P.real {ω | 2 * s ≤ globalScore μ δ Z (i + j) ω} := by
  have hdisj : Disjoint (idxBox 0 i 0 j) (idxBox i j j i) := by
    rw [Set.disjoint_left]
    rintro (x | x) h1 h2 <;> simp [idxBox] at h1 h2 <;> omega
  have hind := measureReal_inter_eq P Z hZ hdisj
    (measurableSet_winScore μ δ Z 0 i 0 j (Set.Ici s) _ subset_rfl)
    (measurableSet_winScore μ δ Z i j j i (Set.Ici s) _ subset_rfl)
  have hswap := measureReal_winScore_swap P Z hZ μ δ hμ hδ i i j j (Set.Ici s)
  have hsub : {ω | winScore μ δ Z 0 i 0 j ω ∈ Set.Ici s} ∩
      {ω | winScore μ δ Z i j j i ω ∈ Set.Ici s} ⊆
        {ω | 2 * s ≤ globalScore μ δ Z (i + j) ω} := by
    rintro ω ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq, Set.mem_Ici] at h1 h2 ⊢
    have h := winScore_append_le μ δ hμ hδ Z 0 i j 0 j i ω
    rw [Nat.zero_add, Nat.zero_add, Nat.add_comm j i] at h
    change _ ≤ winScore μ δ Z 0 (i + j) 0 (i + j) ω
    linarith
  calc P.real {ω | s ≤ winScore μ δ Z 0 i 0 j ω} ^ 2 =
        P.real ({ω | winScore μ δ Z 0 i 0 j ω ∈ Set.Ici s} ∩
          {ω | winScore μ δ Z i j j i ω ∈ Set.Ici s}) := by
        rw [hind, hswap, sq]
        rfl
    _ ≤ _ := measureReal_mono hsub

/-- For `0 ≤ θ ≤ 1` and `s > 0`, `P(S_{k+1} ≥ 2 s) ≤ exp (-(θ 2 s / b + (1 - θ) c (k + 1)))` with
`c = a² / (1 + μ)²`: from `P(S_{k+1} ≥ q (k + 1)) ≤ exp (-(k + 1) r(q))` at `q = 2 s / (k + 1)` and
`r(q) ≥ max (q / b) c`. -/
private lemma prob_globalScore_two_mul_le [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z)
    (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (ha : growthConst P μ δ Z < 0) (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (s : ℝ) (hs : 0 < s) (k : ℕ) :
    P.real {ω | 2 * s ≤ globalScore μ δ Z (k + 1) ω} ≤
      Real.exp (-(θ * (2 * s) / logCoeff P μ δ Z +
        (1 - θ) * (growthConst P μ δ Z ^ 2 / (1 + μ) ^ 2) * (k + 1))) := by
  have hb := logCoeff_pos P Z hZ μ δ hμ hδ ha
  have hk : (0 : ℝ) < k + 1 := by positivity
  by_cases h : 2 * s ≤ k + 1
  · have hq0 : 0 < 2 * s / (k + 1) := div_pos (by linarith) hk
    have hq1 : 2 * s / (k + 1) ≤ 1 := (div_le_one hk).mpr h
    have hqk : 2 * s / (k + 1) * (k + 1) = 2 * s := div_mul_cancel₀ _ hk.ne'
    have hrate := le_rate P Z hZ μ δ hμ hδ ha _ hq0.le hq1
    have hrb := le_logCoeff_mul_rate P Z hZ μ δ hμ hδ ha _ hq0 hq1
    have hP := prob_le_exp_rate P μ δ Z (2 * s / (k + 1)) k
    rw [hqk] at hP
    refine hP.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have h1 : 2 * s / logCoeff P μ δ Z ≤ (k + 1) * rate P μ δ Z (2 * s / (k + 1)) := by
      rw [div_le_iff₀ hb]
      nlinarith [mul_le_mul_of_nonneg_right hrb hk.le]
    have h2 : growthConst P μ δ Z ^ 2 / (1 + μ) ^ 2 * (k + 1) ≤
        (k + 1) * rate P μ δ Z (2 * s / (k + 1)) := by
      nlinarith [mul_le_mul_of_nonneg_right hrate hk.le]
    rw [mul_div_assoc]
    nlinarith [mul_le_mul_of_nonneg_left h1 hθ0,
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hθ1)]
  · have hempty : {ω | 2 * s ≤ globalScore μ δ Z (k + 1) ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have := globalScore_le μ δ hμ hδ Z (k + 1) ω
      push_cast at this
      linarith
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le

/-- Two regions of lengths `i + 1` and `j + 1` score at least `s > 0` with probability at most
`exp (-(θ s / b + (1 - θ) c (i + j + 2) / 2))`, `c = a² / (1 + μ)²`, by the square-root bound. -/
private lemma prob_winScore_le [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (ha : growthConst P μ δ Z < 0) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (s : ℝ)
    (hs : 0 < s) (g i h j : ℕ) :
    P.real {ω | s ≤ winScore μ δ Z g (i + 1) h (j + 1) ω} ≤
      Real.exp (-(θ * s / logCoeff P μ δ Z +
        (1 - θ) * (growthConst P μ δ Z ^ 2 / (1 + μ) ^ 2) / 2 * (i + j + 2))) := by
  have hlaw : P.real {ω | s ≤ winScore μ δ Z g (i + 1) h (j + 1) ω} =
      P.real {ω | s ≤ winScore μ δ Z 0 (i + 1) 0 (j + 1) ω} :=
    measureReal_winScore P Z hZ μ δ g (i + 1) h (j + 1) (Set.Ici s)
  have hsq := sq_prob_winScore_le P Z hZ μ δ hμ hδ (i + 1) (j + 1) s
  rw [show i + 1 + (j + 1) = i + j + 1 + 1 by omega] at hsq
  have hglob := prob_globalScore_two_mul_le P Z hZ μ δ hμ hδ ha θ hθ0 hθ1 s hs (i + j + 1)
  rw [hlaw]
  refine le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le (hsq.trans (hglob.trans_eq ?_))
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The upper bound: `P(M_n ≥ (2 + ε) b log n) → 0`. -/
private lemma tendsto_prob_upper [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (ha : growthConst P μ δ Z < 0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      P.real {ω | (2 + ε) * logCoeff P μ δ Z ≤ M μ δ Z n ω / Real.log n}) atTop (𝓝 0) := by
  have hb := logCoeff_pos P Z hZ μ δ hμ hδ ha
  have hc := growthConst_sq_div_pos P μ δ hμ Z ha
  set θ : ℝ := (2 + ε / 2) / (2 + ε) with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]
    linarith
  set c : ℝ := (1 - θ) * (growthConst P μ δ Z ^ 2 / (1 + μ) ^ 2) / 2 with hc_def
  have hc' : 0 < c := by
    have := sub_pos.mpr hθ1
    positivity
  set r : ℝ := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom (n : ℕ) : ∑ i ∈ Finset.range n, r ^ (i + 1) ≤ 1 / (1 - r) := by
    calc ∑ i ∈ Finset.range n, r ^ (i + 1) ≤ ∑ i ∈ Finset.range n, r ^ i :=
          Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ i)
      _ ≤ 1 / (1 - r) := by
          have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hr0 hr1
          rwa [← Finset.range_eq_Ico, pow_zero] at h
  have hbound (n : ℕ) (hn : 2 ≤ n) :
      P.real {ω | (2 + ε) * logCoeff P μ δ Z ≤ M μ δ Z n ω / Real.log n} ≤
        (1 / (1 - r)) ^ 2 * Real.exp (-(ε / 2 * Real.log n)) := by
    have hn0 : (0 : ℝ) < n := by positivity
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    set s : ℝ := (2 + ε) * logCoeff P μ δ Z * Real.log n with hs_def
    have hs : 0 < s := by positivity
    have hsub : {ω | (2 + ε) * logCoeff P μ δ Z ≤ M μ δ Z n ω / Real.log n} ⊆
        ⋃ g ∈ Finset.range n, ⋃ h ∈ Finset.range n, ⋃ i ∈ Finset.range n,
          ⋃ j ∈ Finset.range n, {ω | s ≤ winScore μ δ Z g (i + 1) h (j + 1) ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      rw [le_div_iff₀ hlog] at hω
      obtain ⟨g, i, h, j, ⟨hi, hgi, hj, hhj⟩, he⟩ := exists_winScore_eq_M μ δ Z n (by omega) ω
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, exists_prop]
      refine ⟨g, by omega, h, by omega, i - 1, by omega, j - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, he]
      exact hω
    have hθs : θ * s / logCoeff P μ δ Z = (2 + ε / 2) * Real.log n := by
      have hb' : logCoeff P μ δ Z ≠ 0 := hb.ne'
      have hε' : 2 + ε ≠ 0 := by positivity
      rw [hs_def, hθ]
      field_simp
    have hterm (g i h j : ℕ) : P.real {ω | s ≤ winScore μ δ Z g (i + 1) h (j + 1) ω} ≤
        Real.exp (-((2 + ε / 2) * Real.log n)) * (r ^ (i + 1) * r ^ (j + 1)) := by
      refine (prob_winScore_le P Z hZ μ δ hμ hδ ha θ hθ0 hθ1.le s hs g i h j).trans_eq ?_
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, hθs]
      congr 1
      push_cast
      ring
    have hnn : (n : ℝ) * n * Real.exp (-((2 + ε / 2) * Real.log n)) =
        Real.exp (-(ε / 2 * Real.log n)) := by
      have : (n : ℝ) * n = Real.exp (Real.log n + Real.log n) := by
        rw [Real.exp_add, Real.exp_log hn0]
      rw [this, ← Real.exp_add]
      congr 1
      ring
    calc P.real {ω | (2 + ε) * logCoeff P μ δ Z ≤ M μ δ Z n ω / Real.log n}
        ≤ ∑ g ∈ Finset.range n, ∑ h ∈ Finset.range n, ∑ i ∈ Finset.range n,
            ∑ j ∈ Finset.range n, P.real {ω | s ≤ winScore μ δ Z g (i + 1) h (j + 1) ω} := by
          refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
          refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
          refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
          refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact measureReal_biUnion_finset_le _ _
      _ ≤ ∑ g ∈ Finset.range n, ∑ h ∈ Finset.range n, ∑ i ∈ Finset.range n,
            ∑ j ∈ Finset.range n,
              Real.exp (-((2 + ε / 2) * Real.log n)) * (r ^ (i + 1) * r ^ (j + 1)) := by
          gcongr with g _ h _ i _ j _
          exact hterm g i h j
      _ = n * n * Real.exp (-((2 + ε / 2) * Real.log n)) *
            ((∑ i ∈ Finset.range n, r ^ (i + 1)) * ∑ j ∈ Finset.range n, r ^ (j + 1)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          simp only [Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ n * n * Real.exp (-((2 + ε / 2) * Real.log n)) * ((1 / (1 - r)) * (1 / (1 - r))) := by
          gcongr
          · exact hgeom n
          · exact hgeom n
      _ = (1 / (1 - r)) ^ 2 * Real.exp (-(ε / 2 * Real.log n)) := by
          rw [← hnn]
          ring
  have hlim : Tendsto (fun n : ℕ => (1 / (1 - r)) ^ 2 * Real.exp (-(ε / 2 * Real.log n)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ε / 2 * Real.log n) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul ((1 / (1 - r)) ^ 2)
    rw [mul_zero] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact hbound n hn

/-! ### The lower bound -/

/-- **Superadditivity in probability.** Two consecutive diagonal blocks are independent, so
`P(S_a ≥ y) P(S_b ≥ z) ≤ P(S_{a+b} ≥ y + z)`. -/
private lemma prob_globalScore_add_ge [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (y z : ℝ) (a b : ℕ) :
    P.real {ω | y ≤ globalScore μ δ Z a ω} * P.real {ω | z ≤ globalScore μ δ Z b ω} ≤
      P.real {ω | y + z ≤ globalScore μ δ Z (a + b) ω} := by
  have hdisj : Disjoint (idxBox 0 a 0 a) (idxBox a b a b) := by
    rw [Set.disjoint_left]
    rintro (x | x) h1 h2 <;> simp [idxBox] at h1 h2 <;> omega
  have hind := measureReal_inter_eq P Z hZ hdisj
    (measurableSet_winScore μ δ Z 0 a 0 a (Set.Ici y) _ subset_rfl)
    (measurableSet_winScore μ δ Z a b a b (Set.Ici z) _ subset_rfl)
  have hlaw := measureReal_winScore P Z hZ μ δ a b a b (Set.Ici z)
  have hsub : {ω | winScore μ δ Z 0 a 0 a ω ∈ Set.Ici y} ∩
      {ω | winScore μ δ Z a b a b ω ∈ Set.Ici z} ⊆
        {ω | y + z ≤ globalScore μ δ Z (a + b) ω} := by
    rintro ω ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq, Set.mem_Ici] at h1 h2 ⊢
    have h := winScore_append_le μ δ hμ hδ Z 0 a b 0 a b ω
    rw [Nat.zero_add] at h
    change _ ≤ winScore μ δ Z 0 (a + b) 0 (a + b) ω
    linarith
  calc P.real {ω | y ≤ globalScore μ δ Z a ω} * P.real {ω | z ≤ globalScore μ δ Z b ω} =
        P.real ({ω | winScore μ δ Z 0 a 0 a ω ∈ Set.Ici y} ∩
          {ω | winScore μ δ Z a b a b ω ∈ Set.Ici z}) := by
        rw [hind, hlaw]
        rfl
    _ ≤ _ := measureReal_mono hsub

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma globalScore_zero_nonneg (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (Z : ℕ ⊕ ℕ → Ω → α)
    (ω : Ω) : 0 ≤ globalScore μ δ Z 0 ω := by
  have h := (optScore_bounds μ δ (window (fun i => Z (Sum.inl i) ω) 0 0)
    (window (fun j => Z (Sum.inr j) ω) 0 0) hμ hδ).1
  have hl (X : ℕ → α) : (window X 0 0).length = 0 := by simp [window]
  rw [hl, hl, Nat.cast_zero, add_zero, mul_zero] at h
  exact h

/-- `P(S_L ≥ q L) ^ m ≤ P(S_{m L} ≥ q m L)`. -/
private lemma pow_prob_le [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (q : ℝ) (L m : ℕ) :
    P.real {ω | q * L ≤ globalScore μ δ Z L ω} ^ m ≤
      P.real {ω | q * ((m * L : ℕ) : ℝ) ≤ globalScore μ δ Z (m * L) ω} := by
  induction m with
  | zero =>
    have huniv : {ω | q * ((0 * L : ℕ) : ℝ) ≤ globalScore μ δ Z (0 * L) ω} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω => ?_
      simp only [Set.mem_ofPred_eq, Nat.zero_mul, Nat.cast_zero, mul_zero]
      exact globalScore_zero_nonneg μ δ hμ hδ Z ω
    rw [huniv, probReal_univ, pow_zero]
  | succ m ih =>
    calc P.real {ω | q * L ≤ globalScore μ δ Z L ω} ^ (m + 1) =
          P.real {ω | q * L ≤ globalScore μ δ Z L ω} ^ m *
            P.real {ω | q * L ≤ globalScore μ δ Z L ω} := pow_succ _ _
      _ ≤ P.real {ω | q * ((m * L : ℕ) : ℝ) ≤ globalScore μ δ Z (m * L) ω} *
            P.real {ω | q * L ≤ globalScore μ δ Z L ω} :=
          mul_le_mul_of_nonneg_right ih measureReal_nonneg
      _ ≤ P.real {ω | q * ((m * L : ℕ) : ℝ) + q * L ≤ globalScore μ δ Z (m * L + L) ω} :=
          prob_globalScore_add_ge P Z hZ μ δ hμ hδ _ _ _ _
      _ = P.real {ω | q * (((m + 1) * L : ℕ) : ℝ) ≤ globalScore μ δ Z ((m + 1) * L) ω} := by
          rw [Nat.succ_mul]
          congr 1
          ext ω
          simp only [Set.mem_ofPred_eq]
          push_cast
          ring_nf

/-- The diagonal blocks `t L + 1, …, t L + L`, `t < N`, are independent and each has the law of
the first: `P(all N block scores < y) = P(S_L < y) ^ N`. -/
private lemma prob_blocks_lt [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (y : ℝ)
    (L N : ℕ) :
    P.real {ω | ∀ t < N, winScore μ δ Z (t * L) L (t * L) L ω < y} =
      P.real {ω | globalScore μ δ Z L ω < y} ^ N := by
  induction N with
  | zero => simp [probReal_univ]
  | succ N ih =>
    have hset : {ω | ∀ t < N + 1, winScore μ δ Z (t * L) L (t * L) L ω < y} =
        {ω | ∀ t < N, winScore μ δ Z (t * L) L (t * L) L ω < y} ∩
          {ω | winScore μ δ Z (N * L) L (N * L) L ω ∈ Set.Iio y} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iio, Nat.forall_lt_succ_right]
    have hdisj : Disjoint (idxBox 0 (N * L) 0 (N * L)) (idxBox (N * L) L (N * L) L) := by
      rw [Set.disjoint_left]
      rintro (x | x) h1 h2 <;> simp [idxBox] at h1 h2 <;> omega
    have hmeas : MeasurableSet[boxSigma Z (idxBox 0 (N * L) 0 (N * L))]
        {ω | ∀ t < N, winScore μ δ Z (t * L) L (t * L) L ω < y} := by
      have h : {ω | ∀ t < N, winScore μ δ Z (t * L) L (t * L) L ω < y} =
          ⋂ t ∈ Finset.range N, {ω | winScore μ δ Z (t * L) L (t * L) L ω ∈ Set.Iio y} := by
        ext ω
        simp
      rw [h]
      refine Finset.measurableSet_biInter _ fun t ht =>
        measurableSet_winScore μ δ Z _ _ _ _ _ _ ?_
      have htN : t * L + L ≤ N * L := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right L (Finset.mem_range.mp ht)
      rintro (x | x) hx <;> simp only [idxBox, Set.mem_ofPred_eq, Sum.elim_inl,
        Sum.elim_inr] at hx ⊢ <;> omega
    rw [hset, measureReal_inter_eq P Z hZ hdisj hmeas
      (measurableSet_winScore μ δ Z _ _ _ _ (Set.Iio y) _ subset_rfl), ih,
      measureReal_winScore P Z hZ μ δ (N * L) L (N * L) L (Set.Iio y), pow_succ]
    rfl

/-- `C exp (γ log n) / (A log n + B) - C → ∞`, so its negative exponential tends to `0`. -/
private lemma tendsto_exp_neg_aux (A B C γ : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => Real.exp (-(C * Real.exp (γ * Real.log n) /
      (A * Real.log n + B) - C))) atTop (𝓝 0) := by
  have hF : Tendsto (fun x : ℝ => C * Real.exp (γ * x) / (A * x + B) - C) atTop atTop := by
    have hlin : Tendsto (fun x : ℝ => C * γ ^ 2 / (2 * (A + B)) * x + -C) atTop atTop :=
      tendsto_atTop_add_const_right _ (-C) (tendsto_id.const_mul_atTop (by positivity))
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hexp := Real.quadratic_le_exp_of_nonneg (show 0 ≤ γ * x by positivity)
    have hden : 0 < A * x + B := by positivity
    have key : C * γ ^ 2 / (2 * (A + B)) * x ≤ C * Real.exp (γ * x) / (A * x + B) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hden]
      have h1 : γ ^ 2 * x * (A * x + B) ≤ γ ^ 2 * x ^ 2 * (A + B) := by
        have : x * (A * x + B) ≤ x ^ 2 * (A + B) := by
          nlinarith [mul_nonneg (mul_nonneg hB.le (by linarith : (0 : ℝ) ≤ x - 1))
            (by linarith : (0 : ℝ) ≤ x)]
        nlinarith [sq_nonneg γ]
      have h2 : γ ^ 2 * x ^ 2 ≤ 2 * Real.exp (γ * x) := by nlinarith [sq_nonneg (γ * x)]
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ C * (A + B))]
    linarith
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (hF.comp hlog)

/-- At a fixed `n ≥ 2`: if `D log n < q L` then `M_n ≤ D log n` forces every one of the
`n / L` diagonal blocks of length `L` to score below `q L`, so
`P(M_n / log n ≤ D) ≤ exp (-(n / L) P(S_L ≥ q L))`. -/
private lemma prob_M_div_log_le [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (D q : ℝ)
    (n L : ℕ) (hn : 2 ≤ n) (hL : 0 < L) (hqL : D * Real.log n < q * L) :
    P.real {ω | M μ δ Z n ω / Real.log n ≤ D} ≤
      Real.exp (-((n / L : ℕ) * P.real {ω | q * L ≤ globalScore μ δ Z L ω})) := by
  have hx0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hsub : {ω | M μ δ Z n ω / Real.log n ≤ D} ⊆
      {ω | ∀ t < n / L, winScore μ δ Z (t * L) L (t * L) L ω < q * L} := by
    intro ω hω t ht
    simp only [Set.mem_ofPred_eq] at hω
    rw [div_le_iff₀ hx0] at hω
    have htL : t * L + L ≤ n := by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right L ht).trans (Nat.div_mul_le_self n L)
    have hle := winScore_le_M μ δ Z n ω (t * L) L (t * L) L ⟨hL, htL, hL, htL⟩
    linarith
  have hcompl : P.real {ω | globalScore μ δ Z L ω < q * L} =
      1 - P.real {ω | q * L ≤ globalScore μ δ Z L ω} := by
    rw [← probReal_compl_eq_one_sub
      (measurableSet_le measurable_const (globalScore_measurable P Z hZ μ δ L))]
    congr 1
    ext ω
    simp
  have hπ1 : P.real {ω | q * L ≤ globalScore μ δ Z L ω} ≤ 1 := measureReal_le_one
  refine (measureReal_mono hsub).trans ?_
  rw [prob_blocks_lt P Z hZ μ δ (q * L) L (n / L), hcompl]
  generalize P.real {ω | q * L ≤ globalScore μ δ Z L ω} = π at hπ1 ⊢
  calc (1 - π) ^ (n / L) ≤ Real.exp (-π) ^ (n / L) :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-π)]) _
    _ = Real.exp (-((n / L : ℕ) * π)) := by
        rw [← Real.exp_nat_mul]
        ring_nf

/-- The arithmetic of the lower bound: with `m ≤ K log n + 1`, `K = D / (q (k + 1))`,
`C = exp (-r' (k + 1))` and `π ≥ C ^ m`,
`(n / (m (k + 1))) π ≥ C exp ((1 - r' D / q) log n) / ((D / q) log n + k + 1) - C`. -/
private lemma lower_real_aux (n k m : ℕ) (K D q r' π : ℝ) (hn : 2 ≤ n) (hq : 0 < q)
    (hD : 0 < D) (hr' : 0 < r') (hK : K = D / (q * (k + 1)))
    (hm_le : (m : ℝ) ≤ K * Real.log n + 1) (hm : 0 < m)
    (hπ : Real.exp (-(r' * (k + 1))) ^ m ≤ π) :
    Real.exp (-(r' * (k + 1))) * Real.exp ((1 - r' * D / q) * Real.log n) /
        (D / q * Real.log n + (k + 1)) - Real.exp (-(r' * (k + 1))) ≤
      ((n / (m * (k + 1)) : ℕ) : ℝ) * π := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hx0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hθK : r' * (k + 1) * K = r' * D / q := by
    rw [hK]
    field_simp
  have hAK : D / q = K * (k + 1) := by
    rw [hK]
    field_simp
  have hCe : 0 ≤ Real.exp (-(r' * (k + 1))) * Real.exp (-(r' * D / q * Real.log n)) := by
    positivity
  -- `π ≥ C exp (-θ log n)`
  have hπ' : Real.exp (-(r' * (k + 1))) * Real.exp (-(r' * D / q * Real.log n)) ≤ π := by
    refine le_trans ?_ hπ
    rw [← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp, ← hθK]
    nlinarith [mul_le_mul_of_nonneg_left hm_le (by positivity : (0 : ℝ) ≤ r' * (k + 1))]
  -- `n / L ≥ exp (log n) / (A log n + B) - 1`
  have hLpos : 0 < m * (k + 1) := Nat.mul_pos hm (Nat.succ_pos _)
  have hL0 : (0 : ℝ) < ((m * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hLpos
  have hN : Real.exp (Real.log n) / (D / q * Real.log n + (k + 1)) - 1 ≤
      ((n / (m * (k + 1)) : ℕ) : ℝ) := by
    have h1 : (n : ℝ) < (n / (m * (k + 1)) : ℕ) * ((m * (k + 1) : ℕ) : ℝ) +
        ((m * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_div_mul_add hLpos
    have h2 : ((m * (k + 1) : ℕ) : ℝ) ≤ D / q * Real.log n + (k + 1) := by
      rw [hAK]
      push_cast
      nlinarith
    have h3 : Real.exp (Real.log n) / (D / q * Real.log n + (k + 1)) ≤
        n / ((m * (k + 1) : ℕ) : ℝ) := by
      rw [Real.exp_log hn0]
      exact div_le_div_of_nonneg_left hn0.le hL0 h2
    have h4 : (n : ℝ) / ((m * (k + 1) : ℕ) : ℝ) - 1 < (n / (m * (k + 1)) : ℕ) := by
      rw [div_sub_one hL0.ne', div_lt_iff₀ hL0]
      linarith
    linarith
  have hθx : Real.exp (-(r' * D / q * Real.log n)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hsplit : Real.exp (-(r' * (k + 1))) * Real.exp ((1 - r' * D / q) * Real.log n) /
      (D / q * Real.log n + (k + 1)) =
        (Real.exp (Real.log n) / (D / q * Real.log n + (k + 1))) *
          (Real.exp (-(r' * (k + 1))) * Real.exp (-(r' * D / q * Real.log n))) := by
    rw [show (1 - r' * D / q) * Real.log n = Real.log n + -(r' * D / q * Real.log n) by ring,
      Real.exp_add]
    ring
  rw [hsplit]
  have hN0 : (0 : ℝ) ≤ ((n / (m * (k + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hC1 : Real.exp (-(r' * (k + 1))) * Real.exp (-(r' * D / q * Real.log n)) ≤
      Real.exp (-(r' * (k + 1))) :=
    mul_le_of_le_one_right (Real.exp_pos _).le hθx
  nlinarith [mul_le_mul_of_nonneg_right hN hCe, mul_le_mul_of_nonneg_left hπ' hN0]

/-- The lower bound: `P(M_n ≤ (1 - ε) b log n) → 0` for `0 < ε < 1`. -/
private lemma tendsto_prob_lower [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (ha : growthConst P μ δ Z < 0) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ =>
      P.real {ω | M μ δ Z n ω / Real.log n ≤ (1 - ε) * logCoeff P μ δ Z}) atTop (𝓝 0) := by
  have hb := logCoeff_pos P Z hZ μ δ hμ hδ ha
  -- a threshold `q` with `q / r(q) > (1 - ε / 2) b`
  have hne : ((fun q => q / rate P μ δ Z q) '' Set.Ioc 0 1).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (⟨one_pos, le_rfl⟩ : (1 : ℝ) ∈ Set.Ioc 0 1)⟩
  obtain ⟨_, ⟨q, ⟨hq0, hq1⟩, rfl⟩, hq⟩ := exists_lt_of_lt_csSup hne
    (show (1 - ε / 2) * logCoeff P μ δ Z < logCoeff P μ δ Z by nlinarith)
  have hr := rate_pos_of_growthConst_neg P Z hZ μ δ hμ hδ ha q hq0.le hq1
  obtain ⟨D, hD⟩ : ∃ D, D = (1 - ε) * logCoeff P μ δ Z := ⟨_, rfl⟩
  rw [← hD]
  have hD0 : 0 < D := by
    rw [hD]
    exact mul_pos (by linarith) hb
  have hDr : D * rate P μ δ Z q < q := by
    have h1 : (1 - ε / 2) * logCoeff P μ δ Z * rate P μ δ Z q < q := by
      rwa [lt_div_iff₀ hr] at hq
    rw [hD]
    nlinarith [mul_pos hb hr]
  -- a rate `r' > r(q)` with `D r' < q`, and a block length `k + 1` with
  -- `P(S_{k+1} ≥ q (k + 1)) > exp (-r' (k + 1))`
  obtain ⟨r', hr'1, hr'2⟩ := exists_between (show rate P μ δ Z q < q / D by
    rw [lt_div_iff₀ hD0, mul_comm]
    exact hDr)
  have hDr' : D * r' < q := by
    rw [lt_div_iff₀ hD0] at hr'2
    linarith
  have hr' : 0 < r' := hr.trans hr'1
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (show rate P μ δ Z q < r' from hr'1)
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hp₀ : 0 < P.real {ω | q * (k + 1) ≤ globalScore μ δ Z (k + 1) ω} := by
    have h := prob_globalScore_pos P Z hZ μ δ hμ hδ q hq1 (k + 1)
    push_cast at h
    exact h
  have hp₀' : Real.exp (-(r' * (k + 1))) <
      P.real {ω | q * (k + 1) ≤ globalScore μ δ Z (k + 1) ω} := by
    rw [div_lt_iff₀ hk1] at hk
    exact (Real.lt_log_iff_exp_lt hp₀).mp (by linarith)
  have hθ1 : r' * D / q < 1 := by
    rw [div_lt_one hq0]
    linarith
  have hbound (n : ℕ) (hn : 2 ≤ n) : P.real {ω | M μ δ Z n ω / Real.log n ≤ D} ≤
      Real.exp (-(Real.exp (-(r' * (k + 1))) * Real.exp ((1 - r' * D / q) * Real.log n) /
        (D / q * Real.log n + (k + 1)) - Real.exp (-(r' * (k + 1))))) := by
    have hx0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hK0 : 0 ≤ D / (q * (k + 1)) * Real.log n := by positivity
    have hm_lt : D / (q * (k + 1)) * Real.log n <
        (⌊D / (q * (k + 1)) * Real.log n⌋₊ + 1 : ℕ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have hm_le : ((⌊D / (q * (k + 1)) * Real.log n⌋₊ + 1 : ℕ) : ℝ) ≤
        D / (q * (k + 1)) * Real.log n + 1 := by
      push_cast
      linarith [Nat.floor_le hK0]
    have hqL : D * Real.log n <
        q * (((⌊D / (q * (k + 1)) * Real.log n⌋₊ + 1) * (k + 1) : ℕ) : ℝ) := by
      have hKq : q * (k + 1) * (D / (q * (k + 1))) = D := by
        field_simp
      push_cast
      push_cast at hm_lt
      nlinarith [mul_lt_mul_of_pos_left hm_lt (by positivity : (0 : ℝ) < q * (k + 1))]
    have h7 := prob_M_div_log_le P Z hZ μ δ D q n _ hn
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hqL
    have hpow := pow_prob_le P Z hZ μ δ hμ hδ q (k + 1) (⌊D / (q * (k + 1)) * Real.log n⌋₊ + 1)
    rw [show ((k + 1 : ℕ) : ℝ) = k + 1 by push_cast; ring] at hpow
    have hπ := (pow_le_pow_left₀ (Real.exp_pos _).le hp₀'.le _).trans hpow
    have h8 := lower_real_aux n k (⌊D / (q * (k + 1)) * Real.log n⌋₊ + 1) _ D q r' _ hn hq0
      hD0 hr' rfl hm_le (Nat.succ_pos _) hπ
    exact h7.trans (Real.exp_le_exp.mpr (neg_le_neg h8))
  have hlim := tendsto_exp_neg_aux (D / q) (k + 1) (Real.exp (-(r' * (k + 1)))) (1 - r' * D / q)
    (by positivity) hk1 (Real.exp_pos _) (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact hbound n hn

/-- **Logarithmic regime** (Arratia and Waterman 1994, Lemma 2): for i.i.d. letters from a
countable alphabet with measurable singletons, under a probability measure, and finite penalties
`0 ≤ μ`, `0 ≤ δ`, if `a(μ, δ) < 0` then for every `ε > 0`,
`P((1 - ε) b < M_n / log n < (2 + ε) b) → 1`, where `b = max_{q ≥ 0} q / r(q)`.

Source: Arratia and Waterman (1994), Lemma 2 and equation (9) (p.206). -/
public theorem tendsto_prob_localScore_log_window [Countable α]
    [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ)
    (ha : growthConst P μ δ Z < 0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => P.real {ω | (1 - ε) * logCoeff P μ δ Z < M μ δ Z n ω / Real.log n ∧
        M μ δ Z n ω / Real.log n < (2 + ε) * logCoeff P μ δ Z}) atTop (𝓝 1) := by
  have hb := logCoeff_pos P Z hZ μ δ hμ hδ ha
  have hε' : 0 < min ε (1 / 2) := lt_min hε one_half_pos
  have hU := tendsto_prob_upper P Z hZ μ δ hμ hδ ha ε hε
  have hL := tendsto_prob_lower P Z hZ μ δ hμ hδ ha (min ε (1 / 2)) hε'
    ((min_le_right _ _).trans_lt one_half_lt_one)
  have hlow (n : ℕ) :
      1 - P.real {ω | (2 + ε) * logCoeff P μ δ Z ≤ M μ δ Z n ω / Real.log n} -
          P.real {ω | M μ δ Z n ω / Real.log n ≤ (1 - min ε (1 / 2)) * logCoeff P μ δ Z} ≤
        P.real {ω | (1 - ε) * logCoeff P μ δ Z < M μ δ Z n ω / Real.log n ∧
          M μ δ Z n ω / Real.log n < (2 + ε) * logCoeff P μ δ Z} := by
    have hmin : (1 - ε) * logCoeff P μ δ Z ≤ (1 - min ε (1 / 2)) * logCoeff P μ δ Z :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_left ε (1 / 2)]) hb.le
    have hcover : (Set.univ : Set Ω) ⊆
        {ω | (1 - ε) * logCoeff P μ δ Z < M μ δ Z n ω / Real.log n ∧
          M μ δ Z n ω / Real.log n < (2 + ε) * logCoeff P μ δ Z} ∪
        {ω | (2 + ε) * logCoeff P μ δ Z ≤ M μ δ Z n ω / Real.log n} ∪
        {ω | M μ δ Z n ω / Real.log n ≤ (1 - min ε (1 / 2)) * logCoeff P μ δ Z} := by
      intro ω _
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      by_cases h1 : (1 - ε) * logCoeff P μ δ Z < M μ δ Z n ω / Real.log n
      · by_cases h2 : M μ δ Z n ω / Real.log n < (2 + ε) * logCoeff P μ δ Z
        · exact Or.inl (Or.inl ⟨h1, h2⟩)
        · exact Or.inl (Or.inr (not_lt.mp h2))
      · exact Or.inr ((not_lt.mp h1).trans hmin)
    have h := (measureReal_mono (μ := P) hcover (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans
      (add_le_add_left (measureReal_union_le _ _) _))
    rw [probReal_univ] at h
    linarith
  have hlim := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hU).sub hL
  rw [sub_zero, sub_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow
    fun n => measureReal_le_one

end WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted
