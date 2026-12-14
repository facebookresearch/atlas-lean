/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.Shearer
public import MathlibExt.InformationTheory.FiniteEntropy
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype

/-!
# Han's subset entropy inequalities

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §1.5, Theorem 1.7, (1.15)–(1.16), pp. 17–18. Its proof also gives
concavity without subtraction. Here finite clippings give inequalities valid even for
infinite entropies.
-/

public section

open Finset Equiv
open scoped BigOperators

namespace InformationTheory

private noncomputable def layer {ι : Type*} [Fintype ι] (f : Finset ι → ℝ) (k : ℕ) :=
  𝔼 s ∈ (univ : Finset ι).powersetCard k, f s

private theorem layer_eq_sym {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) (s : Finset ι) :
    layer f s.card = 𝔼 σ : Perm ι, f (s.map σ.toEmbedding) := by
  classical
  let L := (univ : Finset ι).powersetCard s.card
  have reindex (σ : Perm ι) : (𝔼 t ∈ L, f t) = 𝔼 t ∈ L, f (t.map σ.toEmbedding) := by
    symm
    apply expect_equiv σ.finsetCongr <;> simp [L]
  have invariant (t : Finset ι) (ht : t ∈ L) :
      (𝔼 σ : Perm ι, f (t.map σ.toEmbedding)) = 𝔼 σ : Perm ι, f (s.map σ.toEmbedding) := by
    obtain ⟨π, rfl⟩ := Perm.exists_map_finset_eq s t (mem_powersetCard.mp ht).2.symm
    apply Fintype.expect_equiv (Equiv.mulRight π)
    intro σ
    rw [map_map]
    rfl
  have hn : L.Nonempty := ⟨s, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  calc layer f s.card = 𝔼 _σ : Perm ι, 𝔼 t ∈ L, f t := (Fintype.expect_const _).symm
    _ = 𝔼 σ : Perm ι, 𝔼 t ∈ L, f (t.map σ.toEmbedding) := expect_congr rfl fun σ _ ↦ reindex σ
    _ = 𝔼 t ∈ L, 𝔼 σ : Perm ι, f (t.map σ.toEmbedding) := expect_comm ..
    _ = _ := (expect_congr rfl invariant).trans (expect_const hn _)

private theorem layer_mono {ι : Type*} [Fintype ι] (f : Finset ι → ℝ) (hm : Monotone f)
    {k : ℕ} (hk : k < Fintype.card ι) : layer f k ≤ layer f (k + 1) := by
  classical
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (by simpa using hk.le)
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := s) (t := univ) (by simpa [hs])
  have hi' := card_insert_of_notMem hi
  rw [← hs, ← hi', layer_eq_sym f s, layer_eq_sym f (insert i s)]
  exact expect_le_expect fun σ _ ↦ hm (map_subset_map.mpr (subset_insert ..))

private theorem layer_concave {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Finset ι → ℝ)
    (hsub : ∀ a b, f (a ∪ b) + f (a ∩ b) ≤ f a + f b) {k : ℕ} (hk : k + 2 ≤ Fintype.card ι) :
    layer f (k + 2) + layer f k ≤ layer f (k + 1) + layer f (k + 1) := by
  classical
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (by simp; omega : k ≤ _)
  obtain ⟨i, j, hi, hj, hij⟩ := one_lt_card_iff.mp (show 1 < sᶜ.card by rw [card_compl, hs]; omega)
  simp only [mem_compl] at hi hj
  let a := insert i s
  let b := insert j s
  have ha : a.card = k + 1 := by simp [a, hi, hs]
  have hb : b.card = k + 1 := by simp [b, hj, hs]
  have hu : (a ∪ b).card = k + 2 := by simp [a, b, hi, hj, hij.symm, hs]
  have hI : (a ∩ b).card = k := by convert hs using 1; congr 1; ext; simp [a, b]; grind
  conv_lhs => lhs; rw [← hu, layer_eq_sym]
  conv_lhs => rhs; rw [← hI, layer_eq_sym]
  conv_rhs => lhs; rw [← ha, layer_eq_sym]
  conv_rhs => rhs; rw [← hb, layer_eq_sym]
  rw [← expect_add_distrib, ← expect_add_distrib]
  apply expect_le_expect
  intro σ _
  simpa only [map_union, map_inter] using hsub (a.map σ.toEmbedding) (b.map σ.toEmbedding)

private theorem layer_ratio {f : ℕ → ℝ} {n : ℕ} (h0 : f 0 = 0)
    (hc : ∀ k, k + 2 ≤ n → f (k + 2) + f k ≤ f (k + 1) + f (k + 1)) :
    ∀ t, t + 1 ≤ n → (t : ℝ) * (f (t + 1) - f t) ≤ f t := by
  intro t
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hdiff := hc t ht
    have hmul := mul_le_mul_of_nonneg_left
      (show f (t + 2) - f (t + 1) ≤ f (t + 1) - f t by linarith) (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
    push_cast
    linarith

open Filter MeasureTheory MathlibExt.InformationTheory.Shearer
open scoped BigOperators ENNReal Topology

/-- Clip each coordinate to `m`, retaining `m` as the overflow symbol. -/
private def hanClip {ι : Type*} (m : ℕ) (x : ι → ℕ) : ι → Fin (m + 1) :=
  fun i ↦ ⟨min (x i) m, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Law of the clipped vector. -/
private noncomputable def hanClippedLaw {ι : Type*} (p : PMF (ι → ℕ)) (m : ℕ) :
    PMF (ι → Fin (m + 1)) :=
  p.map (hanClip m)

/-- Restriction to the coordinates in `S`. -/
private def hanRestrict {n : ℕ} {α : Type*} (S : Finset (Fin n)) (x : Fin n → α) : S → α :=
  fun i ↦ x i.val

/-- Expected surprisal in bits, without any finiteness assumption on the entropy. -/
private noncomputable def hanEntropyBits {α : Type*} (q : PMF α) : ℝ≥0∞ :=
  ∑' x, q x * surprisal (q x)

/-- The finer clipping fiber through `x` has no more mass than the coarser one. -/
private lemma hanClipMass_antitone {ι : Type*} (q : PMF (ι → ℕ)) (x : ι → ℕ) :
    Antitone fun m ↦ hanClippedLaw q m (hanClip m x) := by
  classical
  intro m k hmk
  simp only [hanClippedLaw, PMF.map_apply]
  apply tsum_le_tsum
  intro y
  by_cases h : hanClip k x = hanClip k y
  · have he : hanClip m x = hanClip m y := by
      funext i
      apply Fin.ext
      have hi : min (x i) k = min (y i) k := congrArg Fin.val (congrFun h i)
      change min (x i) m = min (y i) m
      omega
    simp [h, he]
  · simp [h]

/-- Above every coordinate of `x`, the clipping fiber through `x` is the singleton `{x}`. -/
private lemma hanClipMass_eventually {ι : Type*} [Finite ι] (q : PMF (ι → ℕ)) (x : ι → ℕ) :
    ∀ᶠ m in atTop, hanClippedLaw q m (hanClip m x) = q x := by
  classical
  let _ := Fintype.ofFinite ι
  filter_upwards [eventually_gt_atTop (Finset.univ.sup x)] with m hm
  have hf (y : ι → ℕ) : hanClip m x = hanClip m y ↔ x = y := by
    refine ⟨fun h ↦ funext fun i ↦ ?_, congrArg (hanClip m)⟩
    have hi : min (x i) m = min (y i) m := congrArg Fin.val (congrFun h i)
    have hlt : x i < m := lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hm
    omega
  simp only [hanClippedLaw, PMF.map_apply, hf, tsum_ite_eq']

/-- Decreasing finite masses have increasing surprisal, including at zero mass. -/
private lemma hanSurprisal_le {a b : ℝ≥0∞} (hab : a ≤ b) (hb : b ≠ ∞) :
    surprisal b ≤ surprisal a := by
  by_cases ha : a = 0
  · simp [ha, surprisal_zero]
  have hb₀ : b ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr ha).trans_le hab)
  rw [surprisal_of_ne_zero hb₀, surprisal_of_ne_zero ha]
  exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.logb_le_logb_of_le one_lt_two
    (ENNReal.toReal_pos ha (ne_top_of_le_ne_top hb hab)) (ENNReal.toReal_mono hb hab)))

/-- Integrate the surprisal of the clipped atom on the original probability space. Its
integrand increases to the original atom's surprisal, with eventual equality at each atom. -/
private lemma hanEntropyBits_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι] (q : PMF (ι → ℕ)) :
    Tendsto (fun m ↦ crossEntropy (hanClippedLaw q m) (hanClippedLaw q m)) atTop
      (𝓝 (hanEntropyBits q)) := by
  let f (m : ℕ) (x : ι → ℕ) := surprisal (hanClippedLaw q m (hanClip m x))
  have h := lintegral_tendsto_of_tendsto_of_monotone (μ := q.toMeasure) (f := f)
    (F := fun x ↦ surprisal (q x)) (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (ae_of_all _ fun x m k hmk ↦ hanSurprisal_le (hanClipMass_antitone q x hmk)
      (PMF.apply_ne_top _ _))
    (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <| (hanClipMass_eventually q x).mono
      fun m hm ↦ by simp [f, hm])
  have hfin (m : ℕ) : ∫⁻ x, f m x ∂q.toMeasure =
      crossEntropy (hanClippedLaw q m) (hanClippedLaw q m) := by
    rw [← lintegral_surprisal, hanClippedLaw, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
      lintegral_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have hinf : ∫⁻ x, surprisal (q x) ∂q.toMeasure = hanEntropyBits q := by
    rw [lintegral_countable', hanEntropyBits]
    exact tsum_congr fun x ↦ by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      mul_comm]
  simpa only [hfin, hinf] using h

/-- The real marginal used by Shearer's inequality is the restriction pushforward's mass. -/
private lemma hanFiniteMarginal {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF (Fin n → α)) (S : Finset (Fin n)) (y : S → α) :
    shearerMarginal (fun x ↦ (p x).toReal) S y = ((p.map (hanRestrict S)) y).toReal := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro x _
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact (h₂ h₁.symm).elim
    · exact (h₁ h₂.symm).elim
    · simp
  · intro x _
    split <;> simp [PMF.apply_ne_top]

/-- Shearer's finite marginal entropy is self-cross-entropy in bits times `log 2`. -/
private lemma hanFiniteEntropy {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF (Fin n → α)) (S : Finset (Fin n)) :
    ENNReal.ofReal (shearerMarginalEntropy (fun x ↦ (p x).toReal) S) =
      crossEntropy (p.map (hanRestrict S)) (p.map (hanRestrict S)) *
        ENNReal.ofReal (Real.log 2) := by
  rw [crossEntropy_eq_shannonEntropy_add_klDiv, klDiv_self, ENNReal.zero_div, add_zero,
    ← ENNReal.ofReal_mul (shannonEntropy_nonneg _)]
  congr 1
  rw [shannonEntropy, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne', shearerMarginalEntropy,
    ← Finset.sum_neg_distrib]
  simp only [hanFiniteMarginal, Real.negMulLog, neg_mul]

/-- For any coordinate set `S`, including the empty set, clipping at level `m` gives
finite marginal entropies converging in `[0, ∞]` to the marginal entropy in nats. -/
private theorem hanMarginalEntropy_tendsto {n : ℕ} (p : PMF (Fin n → ℕ)) (S : Finset (Fin n)) :
    Tendsto (fun m ↦ ENNReal.ofReal
      (shearerMarginalEntropy (fun x ↦ (hanClippedLaw p m x).toReal) S)) atTop
      (𝓝 (hanEntropyBits (p.map (hanRestrict S)) * ENNReal.ofReal (Real.log 2))) := by
  have hcomm (m : ℕ) : (hanClippedLaw p m).map (hanRestrict S) =
      hanClippedLaw (p.map (hanRestrict S)) m := by
    simp only [hanClippedLaw, PMF.map_comp]
    rfl
  simp only [hanFiniteEntropy, hcomm]
  exact ENNReal.Tendsto.mul_const (hanEntropyBits_tendsto (p.map (hanRestrict S)))
    (Or.inr ENNReal.ofReal_ne_top)

open MathlibExt.InformationTheory.Shearer
open scoped ENNReal
open Filter Topology

private theorem finite_profile {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF (Fin n → α)) :
    let H := layer (shearerMarginalEntropy (fun x ↦ (p x).toReal))
    (∀ k, k < n → H k ≤ H (k + 1)) ∧
    (∀ k, k + 2 ≤ n → H (k + 2) + H k ≤ H (k + 1) + H (k + 1)) ∧
    (∀ k, k < n → (k : ℝ) * H (k + 1) ≤ (k + 1 : ℕ) * H k) := by
  intro H
  let h := shearerMarginalEntropy (fun x ↦ (p x).toReal)
  have hprob : ∑ x, (p x).toReal = 1 := by
    simpa [ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), tsum_fintype] using
      congrArg ENNReal.toReal p.tsum_coe
  have h0 : h ∅ = 0 := shearerMarginalEntropy_empty _ hprob
  have hm : Monotone h := fun _ _ hTS ↦
    shearerMarginalEntropy_mono _ (fun _ ↦ ENNReal.toReal_nonneg) _ _ hTS
  have hf0 : H 0 = 0 := by simpa [H, layer, h] using h0
  have hc (k : ℕ) (hk : k + 2 ≤ n) : H (k + 2) + H k ≤ H (k + 1) + H (k + 1) :=
    layer_concave h (shearerMarginalEntropy_submodular _ (fun _ ↦ ENNReal.toReal_nonneg) hprob)
      (by simpa using hk)
  refine ⟨fun k hk ↦ layer_mono h hm (by simpa using hk), hc, ?_⟩
  intro k hk
  have := layer_ratio hf0 hc k hk
  push_cast
  linarith

private theorem finite_marginal_nonneg {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF (Fin n → α)) (s : Finset (Fin n)) :
    0 ≤ shearerMarginalEntropy (fun x ↦ (p x).toReal) s := by
  have hprob : ∑ x, (p x).toReal = 1 := by
    simpa [ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), tsum_fintype] using
      congrArg ENNReal.toReal p.tsum_coe
  rw [← shearerMarginalEntropy_empty _ hprob]
  exact shearerMarginalEntropy_mono _ (fun _ ↦ ENNReal.toReal_nonneg) _ _ (empty_subset _)

/-- **Mean entropy of a coordinate subset.** For a discrete random vector with $n$ coordinates
and $0\le k\le n$, average the marginal entropies in nats over all $k$-element coordinate sets.
The coordinates are labeled by natural numbers, zero-mass outcomes contribute zero, and a
divergent entropy is $+\infty$. For $k>n$ the empty average is taken as zero.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §1.5, Theorem 1.7, p. 17, for the mean over coordinate subsets of
a given size. The zero value for sizes greater than the dimension is a convention of this
definition. -/
@[expose] noncomputable def meanSubsetEntropy {n : ℕ} (p : PMF (Fin n → ℕ)) (k : ℕ) : ℝ≥0∞ :=
  (∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
    let q := p.map (fun x (i : S) ↦ x i.val)
    (∑' y, q y * surprisal (q y)) * ENNReal.ofReal (Real.log 2)) / n.choose k

private noncomputable def clippedMean {n : ℕ} (p : PMF (Fin n → ℕ)) (m k : ℕ) : ℝ :=
  layer (shearerMarginalEntropy (fun x ↦ (hanClippedLaw p m x).toReal)) k

private theorem clippedMean_nonneg {n : ℕ} (p : PMF (Fin n → ℕ)) (m k : ℕ) :
    0 ≤ clippedMean p m k := expect_nonneg (fun s _ ↦ finite_marginal_nonneg _ s)

private theorem clippedMean_tendsto {n : ℕ} (p : PMF (Fin n → ℕ)) {k : ℕ} (hk : k ≤ n) :
    Tendsto (fun m ↦ ENNReal.ofReal (clippedMean p m k)) atTop (𝓝 (meanSubsetEntropy p k)) := by
  have hpos := Nat.choose_pos hk
  have H := tendsto_finsetSum ((univ : Finset (Fin n)).powersetCard k)
    (fun S _ ↦ hanMarginalEntropy_tendsto p S)
  have HH := ((ENNReal.continuous_div_const (n.choose k) (by positivity)).tendsto _).comp H
  have hrestr (s : Finset (Fin n)) : (hanRestrict s : (Fin n → ℕ) → s → ℕ) =
      (fun x i ↦ x i.val) := rfl
  simp only [hanEntropyBits, hrestr] at HH
  simpa only [clippedMean, layer, expect_eq_sum_div_card, card_powersetCard, card_univ,
    Fintype.card_fin, ENNReal.ofReal_div_of_pos (by positivity : 0 < (n.choose k : ℝ)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ finite_marginal_nonneg _ _),
    Function.comp_def, meanSubsetEntropy] using HH

/-- **Zero-coordinate entropy.** For every discrete random vector, the mean entropy of a
zero-element coordinate subset is $0$.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §1.5, proof of Theorem 1.7, p. 17, which sets the zero-index mean
to zero. Here this value is proved from the definition as a subset average. -/
@[simp] theorem meanSubsetEntropy_zero {n : ℕ} (p : PMF (Fin n → ℕ)) :
    meanSubsetEntropy p 0 = 0 := by
  have hf (m : ℕ) : clippedMean p m 0 = 0 := by
    let q := hanClippedLaw p m
    have hsum : ∑ x, (q x).toReal = 1 := by
      simpa [ENNReal.toReal_sum (fun x _ ↦ q.apply_ne_top x), tsum_fintype] using
        congrArg ENNReal.toReal q.tsum_coe
    simpa [clippedMean, layer, q] using shearerMarginalEntropy_empty _ hsum
  symm
  simpa only [hf, ENNReal.ofReal_zero, tendsto_const_nhds_iff] using
    (clippedMean_tendsto p (Nat.zero_le n))

/-- **Han's inequality.** Let $\bar H_k$ be the average marginal entropy in nats over all
$k$-subsets of a discrete $n$-dimensional random vector, with $\bar H_0=0$. The sequence
$\bar H_k$ is nondecreasing for $0\le k\le n$, and $\bar H_k/k$ is nonincreasing for
$1\le k\le n$. The mean entropies also satisfy the concavity inequality
$\bar H_{k+2}+\bar H_k\le2\bar H_{k+1}$ for $k+2\le n$. This says that successive slopes are
nonincreasing when the entropies are finite and avoids subtracting infinite entropies otherwise.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §1.5, Theorem 1.7, (1.15)–(1.16), pp. 17–18. Its proof displays
the additive concavity inequality. Here finite clippings establish all three inequalities for
countably valued coordinates, including infinite marginal entropies. -/
theorem han_inequality {n : ℕ} (p : PMF (Fin n → ℕ)) :
    let H := meanSubsetEntropy p
    (∀ k, k < n → H k ≤ H (k + 1)) ∧
    (∀ k, 0 < k → k < n → H (k + 1) / (k + 1 : ℕ) ≤ H k / k) ∧
    (∀ k, k + 2 ≤ n → H (k + 2) + H k ≤ H (k + 1) + H (k + 1)) := by
  intro H
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact le_of_tendsto_of_tendsto' (clippedMean_tendsto p hk.le) (clippedMean_tendsto p hk)
      fun m ↦ ENNReal.ofReal_le_ofReal ((finite_profile (hanClippedLaw p m)).1 k hk)
  · intro k hk₀ hk
    have lim {j : ℕ} (hj : 0 < j) (hj' : j ≤ n) :=
      ((ENNReal.continuous_div_const (j : ℝ≥0∞) (by positivity)).tendsto _).comp
        (clippedMean_tendsto p hj')
    apply le_of_tendsto_of_tendsto' (lim (by omega : 0 < k + 1) hk) (lim hk₀ hk.le)
    intro m
    have h := (finite_profile (hanClippedLaw p m)).2.2 k hk
    have hdiv : clippedMean p m (k+1) / (k+1 : ℕ) ≤ clippedMean p m k / k := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      simpa only [mul_comm, clippedMean] using h
    simpa only [Function.comp_apply, ENNReal.ofReal_div_of_pos (by positivity : 0 < (k : ℝ)),
      ENNReal.ofReal_div_of_pos (by positivity : 0 < (↑(k+1 : ℕ) : ℝ)), ENNReal.ofReal_natCast]
      using ENNReal.ofReal_le_ofReal hdiv
  · intro k hk
    have h₁ := clippedMean_tendsto p (by omega : k + 1 ≤ n)
    apply le_of_tendsto_of_tendsto' ((clippedMean_tendsto p hk).add
      (clippedMean_tendsto p (by omega : k ≤ n))) (h₁.add h₁)
    intro m
    have hh : clippedMean p m (k+2) + clippedMean p m k ≤
        clippedMean p m (k+1) + clippedMean p m (k+1) :=
      (finite_profile (hanClippedLaw p m)).2.1 k hk
    simpa only [ENNReal.ofReal_add (clippedMean_nonneg ..) (clippedMean_nonneg ..)]
      using ENNReal.ofReal_le_ofReal hh

end InformationTheory
