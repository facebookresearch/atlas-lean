/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.QuartetTest
public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.MLFailure
public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Counting

/-!
# The polynomial regime from a short distinguishing quartet

Suppose that any two regular phylogenies with different split sets are told apart by a
quartet that the first resolves as `ab|cd` with `d(a,b), d(c,d) ≤ W` and the second resolves
differently. The quartet test then bounds the probability that maximum likelihood prefers the
second phylogeny over the first, and a union bound over the regular phylogenies bounds the
probability that maximum likelihood fails.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MeasureTheory MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

/-- **Short distinguishing quartets.** Any two regular phylogenies `T₀`, `T₁` on `n` taxa with
different split sets admit labels `a, b, c, d` such that an edge of `T₀` separates `{a, b}`
from `{c, d}` with `d_{T₀}(a, b) ≤ W` and `d_{T₀}(c, d) ≤ W`, while an edge of `T₁` separates
them as `ac|bd` or as `ad|bc`. -/
def ShortDistinguishing (f g Δ : ℝ) (n : ℕ) (W : ℝ) : Prop :=
  ∀ T₀ ∈ regPhylo f g Δ n, ∀ T₁ ∈ regPhylo f g Δ n, utreeSplitSet T₁ ≠ utreeSplitSet T₀ →
    ∃ a b c d : Fin n,
      (∃ e₀ ∈ utreeEdges T₀, SepQuartet e₀.1 a b c d) ∧
      edgeDist (utreeEdges T₀) a b ≤ W ∧ edgeDist (utreeEdges T₀) c d ≤ W ∧
      ∃ e₁ ∈ utreeEdges T₁, SepQuartet e₁.1 a c b d ∨ SepQuartet e₁.1 a d b c

theorem mem_edgeLengths_of_mem_rtreeEdges {X : Type*} [DecidableEq X] {t : RTree X}
    {e : Finset X × ℝ} (he : e ∈ rtreeEdges t) : e.2 ∈ rtreeEdgeLengths t := by
  induction t with
  | leaf _ => simp [rtreeEdges] at he
  | node a l b r ihl ihr =>
    simp only [rtreeEdges, List.mem_cons, List.mem_append] at he
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append]
    rcases he with rfl | rfl | he | he
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl (ihl he)))
    · exact Or.inr (Or.inr (Or.inr (ihr he)))

theorem mem_edgeLengths_of_mem_utreeEdges {X : Type*} [DecidableEq X] {T : UTree X}
    {e : Finset X × ℝ} (he : e ∈ utreeEdges T) : e.2 ∈ utreeEdgeLengths T := by
  simp only [utreeEdges, List.mem_cons, List.mem_append] at he
  simp only [utreeEdgeLengths, List.mem_cons, List.mem_append]
  rcases he with rfl | he | he
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (mem_edgeLengths_of_mem_rtreeEdges he))
  · exact Or.inr (Or.inr (mem_edgeLengths_of_mem_rtreeEdges he))

theorem sepQuartet_swap_cd {X : Type*} {C : Finset X} {a b c d : X}
    (h : SepQuartet C a b c d) : SepQuartet C a b d c := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2.symm, fun h' => h3 ⟨fun ha => h2.mpr (h'.mp ha), fun hc => h'.mpr (h2.mp hc)⟩⟩

/- The quartet gap `e^{-2W} (1 - e^{-2f})`. -/
noncomputable def quartetGap (f W : ℝ) : ℝ := Real.exp (-2 * W) * (1 - Real.exp (-2 * f))

theorem quartetGap_pos {f : ℝ} (hf : 0 < f) (W : ℝ) : 0 < quartetGap f W := by
  refine mul_pos (Real.exp_pos _) ?_
  have : Real.exp (-2 * f) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/- **Maximum likelihood rarely prefers a wrong phylogeny.** Under `ShortDistinguishing`,
for regular phylogenies `T₀`, `T₁` with different split sets and `k ≥ 1` sites, the `k`-site
law of `T₀` gives the event that the law of `T₁` assigns at least as much mass probability at
most `16 e^{-k γ² / 128}`, where `γ = e^{-2W} (1 - e^{-2f})`. -/
theorem pref_le {f g Δ : ℝ} (hf : 0 < f) {n : ℕ} {W : ℝ} (hSD : ShortDistinguishing f g Δ n W)
    {T₀ T₁ : UTree (Fin n)} (h₀ : T₀ ∈ regPhylo f g Δ n) (h₁ : T₁ ∈ regPhylo f g Δ n)
    (hne : utreeSplitSet T₁ ≠ utreeSplitSet T₀) {k : ℕ} (hk : 0 < k) :
    (datasetLaw T₀ k).real {ω | datasetLaw T₀ k {ω} ≤ datasetLaw T₁ k {ω}} ≤
      16 * Real.exp (-(k : ℝ) * (quartetGap f W / 8) ^ 2 / 2) := by
  obtain ⟨a, b, c, d, ⟨e₀, he₀, hsep₀⟩, hab, hcd, e₁, he₁, hsep₁⟩ := hSD T₀ h₀ T₁ h₁ hne
  have hlab : ∀ {T : UTree (Fin n)}, T ∈ regPhylo f g Δ n → ∀ x : Fin n, x ∈ T.labels :=
    fun hT x => hT.1.2 x
  have hnn : ∀ {T : UTree (Fin n)}, T ∈ regPhylo f g Δ n → ∀ w ∈ utreeEdgeLengths T, 0 ≤ w :=
    fun hT w hw => le_trans hf.le (hT.2 w hw).1
  have hge : ∀ {T : UTree (Fin n)}, T ∈ regPhylo f g Δ n → ∀ e ∈ utreeEdges T, f ≤ e.2 :=
    fun hT e he => (hT.2 _ (mem_edgeLengths_of_mem_utreeEdges he)).1
  have hγ := (quartetGap_pos hf W).le
  -- the population value under `T₀` of the statistic built on `(a, b, c', d')`
  have gap₀ : ∀ {c' d' : Fin n}, SepQuartet e₀.1 a b c' d' →
      edgeDist (utreeEdges T₀) c' d' ≤ W →
      quartetGap f W ≤ quartetVal (leafLaw T₀) a b c' d' := by
    intro c' d' hs hc'd'
    refine le_trans ?_ (quartetVal_ge (hnn h₀) h₀.1.1 (hlab h₀ a) (hlab h₀ b) (hlab h₀ c')
      (hlab h₀ d') he₀ hs)
    unfold quartetGap
    have h1 : Real.exp (-2 * W) ≤
        Real.exp (-(edgeDist (utreeEdges T₀) a b + edgeDist (utreeEdges T₀) c' d')) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : 1 - Real.exp (-2 * f) ≤ 1 - Real.exp (-2 * e₀.2) := by
      have := Real.exp_le_exp.mpr (show -2 * e₀.2 ≤ -2 * f by linarith [hge h₀ e₀ he₀])
      linarith
    have h3 : 0 ≤ 1 - Real.exp (-2 * f) := by
      have : Real.exp (-2 * f) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    exact mul_le_mul h1 h2 h3 (Real.exp_pos _).le
  have hpos₁ : 0 < e₁.2 := lt_of_lt_of_le hf (hge h₁ e₁ he₁)
  rcases hsep₁ with hs₁ | hs₁
  · exact pref_le_of_quartetTest (leafLaw T₀) (leafLaw T₁) hk hγ (gap₀ hsep₀ hcd)
      (quartetVal_neg (hnn h₁) h₁.1.1 (hlab h₁ a) (hlab h₁ b) (hlab h₁ c) (hlab h₁ d) he₁
        hpos₁ hs₁).le
  · refine pref_le_of_quartetTest (leafLaw T₀) (leafLaw T₁) (a := a) (b := b) (c := d) (d := c)
      hk hγ (gap₀ (sepQuartet_swap_cd hsep₀) (by rwa [edgeDist_comm])) ?_
    exact (quartetVal_neg (hnn h₁) h₁.1.1 (hlab h₁ a) (hlab h₁ b) (hlab h₁ d) (hlab h₁ c) he₁
      hpos₁ hs₁).le

/- **Success probability of maximum likelihood.** Under `ShortDistinguishing`, for a
maximum-likelihood estimator `ΨML` over `𝕐^{(n)}_{f,g}[Δ]` with `0 < f`, `0 < Δ`, `n ≥ 2`, a
regular phylogeny `T₀` and `k ≥ 1` sites, `ΨML` recovers the split set of `T₀` with probability
at least `1 - N · 16 e^{-k γ² / 128}`, where `N = (n² (⌊g/Δ⌋ + 2)²)^{2n}` and
`γ = e^{-2W} (1 - e^{-2f})`. -/
theorem successProb_ge {f g Δ : ℝ} (hf : 0 < f) (hΔ : 0 < Δ) {ΨML : ReconMethod}
    (hML : IsMaxLikelihood ΨML f g Δ) {n : ℕ} (hn : 2 ≤ n) {W : ℝ}
    (hSD : ShortDistinguishing f g Δ n W) {T₀ : UTree (Fin n)} (h₀ : T₀ ∈ regPhylo f g Δ n)
    {k : ℕ} (hk : 0 < k) :
    1 - ((n * n * (⌊g / Δ⌋₊ + 2) ^ 2) ^ (2 * n) : ℕ) *
        (16 * Real.exp (-(k : ℝ) * (quartetGap f W / 8) ^ 2 / 2)) ≤ successProb ΨML T₀ k := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_finset_regPhylo (f := f) hΔ (by omega : 1 ≤ n)
  set B := 16 * Real.exp (-(k : ℝ) * (quartetGap f W / 8) ^ 2 / 2)
  set μ := datasetLaw T₀ k
  set F := {data : Fin k → (Fin n → Bool) | ΨML n k data ≠ utreeSplitSet T₀}
  set R := S.filter fun T => T ∈ regPhylo f g Δ n ∧ utreeSplitSet T ≠ utreeSplitSet T₀
  have hμ : IsProbabilityMeasure μ := by
    simp only [μ, datasetLaw]; infer_instance
  have hsub : F ⊆ ⋃ T ∈ R, {ω | μ {ω} ≤ datasetLaw T k {ω}} := by
    intro data hdata
    obtain ⟨T, hT, hne, hle⟩ := exists_pref_of_fail hf hML hn h₀ hdata
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨T, Finset.mem_filter.mpr ⟨hS hT, hT, hne⟩, hle⟩
  have hF : μ.real F ≤ (S.card : ℝ) * B := by
    calc μ.real F ≤ μ.real (⋃ T ∈ R, {ω | μ {ω} ≤ datasetLaw T k {ω}}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ T ∈ R, μ.real {ω | μ {ω} ≤ datasetLaw T k {ω}} := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _T ∈ R, B := Finset.sum_le_sum fun T hT => by
          obtain ⟨-, hTr, hne⟩ := Finset.mem_filter.mp hT
          exact pref_le hf hSD h₀ hTr hne hk
      _ = R.card * B := by simp
      _ ≤ S.card * B := by
          gcongr
          exact Finset.filter_subset _ _
  have hB : 0 ≤ B := by positivity
  have hcardR : (S.card : ℝ) ≤ ((n * n * (⌊g / Δ⌋₊ + 2) ^ 2) ^ (2 * n) : ℕ) := by
    exact_mod_cast hcard
  have hsucc : successProb ΨML T₀ k = 1 - μ.real F := by
    unfold successProb
    rw [show {data : Fin k → (Fin n → Bool) | ΨML n k data = utreeSplitSet T₀} = Fᶜ by
      ext; simp [F]]
    rw [measureReal_compl (Set.toFinite F).measurableSet, probReal_univ]
  rw [hsucc]
  nlinarith

/- `(n² L²)^{2n} ≤ e^{B n²}` with `B = 4 + 4 log L`, for `n ≥ 1` and `L ≥ 1`. -/
theorem card_bound_le_exp {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    (((n * n * L ^ 2) ^ (2 * n) : ℕ) : ℝ) ≤
      Real.exp ((4 + 4 * Real.log L) * (n : ℝ) ^ 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < ((n * n * L ^ 2) ^ (2 * n) : ℕ) := by
    have : 0 < (n * n * L ^ 2) ^ (2 * n) := by positivity
    exact_mod_cast this
  rw [← Real.exp_log hpos]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hlogn : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL'
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn'
  push_cast
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) hlogL, mul_nonneg (by linarith : (0 : ℝ) ≤ n)
    hlogn0]

/- `e^{4 c (log₂ n)} ≤ n^A` when `e^{4c} ≤ 2^A`, with `log₂` the natural-number logarithm. -/
theorem exp_mul_log_le_pow {c : ℝ} {A : ℕ} (hA : Real.exp (4 * c) ≤ 2 ^ A)
    {n : ℕ} (hn : 1 ≤ n) : Real.exp (4 * c * Nat.log 2 n) ≤ (n : ℝ) ^ A := by
  have h1 : Real.exp (4 * c * Nat.log 2 n) = Real.exp (4 * c) ^ Nat.log 2 n := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  rw [h1]
  calc Real.exp (4 * c) ^ Nat.log 2 n ≤ ((2 : ℝ) ^ A) ^ Nat.log 2 n :=
        pow_le_pow_left₀ (Real.exp_pos _).le hA _
    _ = ((2 : ℝ) ^ Nat.log 2 n) ^ A := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (n : ℝ) ^ A := pow_le_pow_left₀ (by positivity) h2 _

/-- **The polynomial regime from short distinguishing quartets.** Let `ΨML` be a
maximum-likelihood estimator over `𝕐_{f,g}[Δ]` with `0 < f`, `0 < Δ` and `0 < δ`. If, for
every `n ≥ 2`, short distinguishing quartets exist with `W = c₁ ⌊log₂ n⌋ + c₂` for constants
`c₁` and `c₂`, then some `K` has `n^K` sites solve the reconstruction problem at every
`n ≥ 2`. The argument is the source's polynomial bound: each wrong phylogeny is compared with the
generating one through a test and (4), and a union bound runs over the regular phylogenies. The
test here, a quartet test, is derived here.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (§2.3, (4))][roch2017phase]. -/
theorem solvesWith_pow_of_shortDistinguishing {f g Δ δ : ℝ} (hf : 0 < f) (hΔ : 0 < Δ)
    (hδ : 0 < δ) {ΨML : ReconMethod} (hML : IsMaxLikelihood ΨML f g Δ) {c₁ c₂ : ℝ}
    (hSD : ∀ n : ℕ, 2 ≤ n → ShortDistinguishing f g Δ n (c₁ * Nat.log 2 n + c₂)) :
    ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → SolvesWith ΨML f g Δ δ n (n ^ K) := by
  set L : ℕ := ⌊g / Δ⌋₊ + 2
  set B : ℝ := 4 + 4 * Real.log L
  have hL : (1 : ℝ) ≤ L := by simp only [L]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊g / Δ⌋₊]
  have hB : 0 ≤ B := by
    have := Real.log_nonneg hL; simp only [B]; linarith
  set β : ℝ := 1 - Real.exp (-2 * f)
  have hβ : 0 < β := by
    have : Real.exp (-2 * f) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    simp only [β]; linarith
  set κ : ℝ := Real.exp (-4 * c₂) * β ^ 2 / 128
  have hκ : 0 < κ := by positivity
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt (Real.exp (4 * c₁)) (by norm_num : (1 : ℝ) < 2)
  set M : ℝ := B + Real.log 16 + |Real.log δ|
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (M / κ) (by norm_num : (1 : ℝ) < 2)
  refine ⟨A + 2 + J, fun n hn T₀ hT₀ => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : 0 < n ^ (A + 2 + J) := by positivity
  have hsucc := successProb_ge hf hΔ hML hn (hSD n hn) hT₀ hk
  refine le_trans ?_ hsucc
  set m : ℕ := Nat.log 2 n
  -- the exponent bound
  have hgap : κ / (n : ℝ) ^ A ≤ (quartetGap f (c₁ * m + c₂) / 8) ^ 2 / 2 := by
    have he := exp_mul_log_le_pow hA.le hn1
    have hsq : (quartetGap f (c₁ * m + c₂) / 8) ^ 2 / 2 =
        Real.exp (-4 * c₂) * β ^ 2 / 128 / Real.exp (4 * c₁ * m) := by
      have e1 : Real.exp (-2 * (c₁ * m + c₂)) ^ 2 =
          Real.exp (-4 * c₂) / Real.exp (4 * c₁ * m) := by
        rw [sq, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
      unfold quartetGap
      rw [div_pow, mul_pow, e1]
      simp only [β]
      field_simp
      ring
    rw [hsq]
    exact div_le_div_of_nonneg_left hκ.le (Real.exp_pos _) he
  have hnA : (0 : ℝ) < (n : ℝ) ^ A := by positivity
  have hexpo : κ * (n : ℝ) ^ 2 * 2 ^ J ≤
      ((n ^ (A + 2 + J) : ℕ) : ℝ) * (quartetGap f (c₁ * m + c₂) / 8) ^ 2 / 2 := by
    have h1 : κ * (n : ℝ) ^ 2 * (n : ℝ) ^ J =
        ((n ^ (A + 2 + J) : ℕ) : ℝ) * (κ / (n : ℝ) ^ A) := by
      push_cast; field_simp; ring
    have h2 : κ * (n : ℝ) ^ 2 * 2 ^ J ≤ κ * (n : ℝ) ^ 2 * (n : ℝ) ^ J := by
      gcongr
    calc κ * (n : ℝ) ^ 2 * 2 ^ J ≤ ((n ^ (A + 2 + J) : ℕ) : ℝ) * (κ / (n : ℝ) ^ A) := h2.trans h1.le
      _ ≤ ((n ^ (A + 2 + J) : ℕ) : ℝ) * ((quartetGap f (c₁ * m + c₂) / 8) ^ 2 / 2) := by
          gcongr
      _ = _ := by ring
  have hMJ : M ≤ κ * 2 ^ J := by
    have := hJ.le; rw [div_le_iff₀ hκ] at this; linarith
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  -- assemble
  have hN := card_bound_le_exp hn1 (show 1 ≤ L by simp only [L]; omega)
  have hlog16 : Real.exp (Real.log 16) = 16 := Real.exp_log (by norm_num)
  have hlogδ : Real.exp (Real.log δ) = δ := Real.exp_log hδ
  have key : (((n * n * L ^ 2) ^ (2 * n) : ℕ) : ℝ) *
      (16 * Real.exp (-((n ^ (A + 2 + J) : ℕ) : ℝ) * (quartetGap f (c₁ * m + c₂) / 8) ^ 2 / 2)) ≤
      δ := by
    calc _ ≤ Real.exp (B * (n : ℝ) ^ 2) *
          (Real.exp (Real.log 16) * Real.exp (-(κ * (n : ℝ) ^ 2 * 2 ^ J))) := by
          rw [hlog16]
          gcongr
          linarith
      _ = Real.exp (B * (n : ℝ) ^ 2 + Real.log 16 - κ * (n : ℝ) ^ 2 * 2 ^ J) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (Real.log δ) := by
          refine Real.exp_le_exp.mpr ?_
          have h16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
          have habs : -Real.log δ ≤ |Real.log δ| := neg_le_abs _
          nlinarith [abs_nonneg (Real.log δ)]
      _ = δ := hlogδ
  simp only [L] at key
  push_cast at key ⊢
  linarith

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
