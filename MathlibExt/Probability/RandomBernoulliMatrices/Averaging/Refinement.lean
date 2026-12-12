/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Averaging.L2Update
public import MathlibExt.Probability.RandomBernoulliMatrices.Averaging.Counting
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.List.GetD

/-!
# The refinement step

Lemma 4.11 and Proposition 4.10 of the paper: `⌊ε n⌋` averaging steps lower the `ℓ∞`-norm of
a preprocessed function by the factor `p / √2 + 1 - p`, outside an event of probability
`exp (-M n)`.

The proof follows the paper. In the first `m = ⌊ε n⌋ / 2` steps, either some average is spike
free at level `H = L / (2 N √n)`, or the `ℓ₂`-norm drops (Proposition 4.7) at many steps, which
the bound `‖g‖₂² ≤ ‖g‖₁ ‖g‖∞` rules out; the binomial tail of the sequential counting bounds
the probability of the alternative. Once an average is spike free, Lemma 4.11 keeps the spikes
at level `√2 H` sparse, and a large value after `2 m` steps forces a path of `m` points carrying
values at least `√2 H`; a union bound over starting points and directions together with
sequential counting finishes the proof. Following the paper's dichotomy, the spike condition at
step `i` is read on the average before that step, and `L ≥ 16 R` gives `H ≥ 8 R / (N √n)`.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset

/-! ### Elementary properties of `averaged` -/

/-- One averaging step, unfolded. -/
private lemma averaged_succ (p : ℝ) (f : ℤ → ℝ) (x : ℕ → ℤ) (k : ℕ) (t : ℤ) :
    averaged p f x (k + 1) t = (1 - p) * averaged p f x k t + p * averaged p f x k (t + x k) :=
  rfl

private lemma averaged_le_averaged {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {f g : ℤ → ℝ}
    (h : ∀ t, f t ≤ g t) (x : ℕ → ℤ) (k : ℕ) (t : ℤ) :
    averaged p f x k t ≤ averaged p g x k t := by
  induction k generalizing t with
  | zero => exact h t
  | succ k ih =>
    rw [averaged_succ, averaged_succ]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih t) (sub_nonneg.2 hp₁))
      (mul_le_mul_of_nonneg_left (ih (t + x k)) hp₀)

private lemma averaged_nonneg_of_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {f : ℤ → ℝ}
    (hf : ∀ t, 0 ≤ f t) (x : ℕ → ℤ) (k : ℕ) (t : ℤ) : 0 ≤ averaged p f x k t := by
  induction k generalizing t with
  | zero => exact hf t
  | succ k ih =>
    rw [averaged_succ]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hp₁) (ih t)) (mul_nonneg hp₀ (ih (t + x k)))

private lemma averaged_affine (p a b : ℝ) (f : ℤ → ℝ) (x : ℕ → ℤ) (k : ℕ) (t : ℤ) :
    averaged p (fun s => a + b * f s) x k t = a + b * averaged p f x k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [averaged_succ, averaged_succ, ih, ih]; ring

/-- Averaging preserves upper bounds on the sums over windows of length `N`. -/
private lemma sum_Ico_averaged_le_of_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {f : ℤ → ℝ}
    {N : ℕ} {c : ℝ} (hf : ∀ a : ℤ, ∑ t ∈ Ico a (a + N), f t ≤ c) (x : ℕ → ℤ) (k : ℕ)
    (a : ℤ) : ∑ t ∈ Ico a (a + N), averaged p f x k t ≤ c := by
  induction k generalizing a with
  | zero => exact hf a
  | succ k ih =>
    simp only [averaged_succ, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ t ∈ Ico a (a + N), averaged p f x k (t + x k) ≤ c := by
      rw [Finset.sum_Ico_add']
      have := ih (a + x k)
      rwa [show a + N + x k = a + x k + N by ring]
    have h1 := ih a
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hp₁), mul_le_mul_of_nonneg_left h2 hp₀]

/-- Once `averaged p f x i` is bounded by `F`, so are all later averages. -/
private lemma averaged_le_of_le_at {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {f : ℤ → ℝ} {F : ℝ}
    {x : ℕ → ℤ} {i k : ℕ} (hi : ∀ t, averaged p f x i t ≤ F) (hik : i ≤ k) (t : ℤ) :
    averaged p f x k t ≤ F := by
  induction k, hik using Nat.le_induction generalizing t with
  | base => exact hi t
  | succ k _ ih =>
    rw [averaged_succ]
    have h1 := ih t
    have h2 := ih (t + x k)
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hp₁), mul_le_mul_of_nonneg_left h2 hp₀]

/-- One averaging step does not increase the `ℓ₂`-norm. -/
private lemma tsum_sq_step_le {h : ℤ → ℝ} (hs : Summable fun t => h t ^ 2) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (y : ℤ) :
    ∑' t, ((1 - p) * h t + p * h (t + y)) ^ 2 ≤ ∑' t, h t ^ 2 := by
  have hs' : Summable fun t => h (t + y) ^ 2 :=
    (Equiv.summable_iff (Equiv.addRight y) (f := fun t => h t ^ 2)).2 hs
  have hpt : ∀ t, ((1 - p) * h t + p * h (t + y)) ^ 2 ≤
      (1 - p) * h t ^ 2 + p * h (t + y) ^ 2 := by
    intro t
    nlinarith [mul_nonneg (mul_nonneg hp₀ (sub_nonneg.2 hp₁)) (sq_nonneg (h t - h (t + y)))]
  have hR : Summable fun t => (1 - p) * h t ^ 2 + p * h (t + y) ^ 2 :=
    (hs.mul_left _).add (hs'.mul_left _)
  calc ∑' t, ((1 - p) * h t + p * h (t + y)) ^ 2
      ≤ ∑' t, ((1 - p) * h t ^ 2 + p * h (t + y) ^ 2) :=
        Summable.tsum_le_tsum hpt (hR.of_nonneg_of_le (fun t => sq_nonneg _) hpt) hR
    _ = ∑' t, h t ^ 2 := by
        have hshift : ∑' t, h (t + y) ^ 2 = ∑' t, h t ^ 2 :=
          (Equiv.addRight y).tsum_eq (fun t => h t ^ 2)
        rw [Summable.tsum_add (hs.mul_left _) (hs'.mul_left _), tsum_mul_left, tsum_mul_left,
          hshift]
        ring

/-- A nonincreasing sequence that drops by `Δ` at every index of `T` drops by `#T * Δ`. -/
private lemma le_sub_card_mul_of_steps {a : ℕ → ℝ} {Δ : ℝ} (hmono : ∀ i, a (i + 1) ≤ a i)
    {T : Finset ℕ} {m : ℕ} (hT : ∀ i ∈ T, a (i + 1) ≤ a i - Δ ∧ i < m) :
    a m ≤ a 0 - #T * Δ := by
  have h1 : ∑ i ∈ range m, (if i ∈ T then Δ else 0) ≤ ∑ i ∈ range m, (a i - a (i + 1)) := by
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · linarith [(hT i hi).1]
    · linarith [hmono i]
  rw [sum_range_sub', sum_ite_mem, sum_const, nsmul_eq_mul] at h1
  have h2 : range m ∩ T = T := by
    rw [inter_eq_right]
    intro i hi
    exact mem_range.2 (hT i hi).2
  rw [h2] at h1
  linarith

private lemma extZ_eq_of_le {K : ℕ} {X Y : Fin K → ℤ} {i : ℕ}
    (h : ∀ j : Fin K, (j : ℕ) ≤ i → X j = Y j) {k : ℕ} (hk : k ≤ i) : extZ X k = extZ Y k := by
  unfold extZ
  split_ifs with hK
  · exact h _ hk
  · rfl

private lemma extZ_update_of_ne {K : ℕ} (X : Fin K → ℤ) (i : Fin K) (a : ℤ) {k : ℕ}
    (hk : k ≠ i) : extZ (Function.update X i a) k = extZ X k := by
  unfold extZ
  split_ifs with h
  · rw [Function.update_of_ne]
    intro he
    exact hk (by rw [← he])
  · rfl

private lemma extZ_update_self {K : ℕ} (X : Fin K → ℤ) (i : Fin K) (a : ℤ) :
    extZ (Function.update X i a) i = a := by
  simp [extZ]

/-- An integer interval `[a, b]` is `[a, a + #[a, b])`. -/
private lemma Icc_eq_Ico_card (a b : ℤ) : Icc a b = Ico a (a + #(Icc a b)) := by
  ext t
  simp only [mem_Icc, mem_Ico, Int.card_Icc]
  omega

/-- Counting over a finite disjoint union of long intervals reduces to counting over one long
interval. -/
private lemma card_filter_le_of_intervals {S : Finset ℤ} {N : ℕ} (hS : IsLongIntervalUnion N S)
    (P : ℤ → Prop) [DecidablePred P] {β : ℝ}
    (h : ∀ (j : ℤ) (l : ℕ), N ≤ l → (#{y ∈ Ico j (j + l) | P y} : ℝ) ≤ β * l) :
    (#{y ∈ S | P y} : ℝ) ≤ β * #S := by
  classical
  obtain ⟨I, hI, hdisj, rfl⟩ := hS
  rw [filter_biUnion, card_biUnion, card_biUnion hdisj, Nat.cast_sum, Nat.cast_sum, mul_sum]
  · refine sum_le_sum fun ab hab => ?_
    have := h ab.1 _ (hI ab hab)
    rwa [← Icc_eq_Ico_card] at this
  · intro u hu v hv huv
    exact (hdisj hu hv huv).mono (filter_subset _ _) (filter_subset _ _)

open Classical in
/-- **Lemma 4.11 of the paper.** Averaging spreads few spikes into few spikes: if `f ≤ 2 H` and
every window of length `N` contains at most `μ N` points where `f ≥ H`, then after any number
of averaging steps every such window contains at most `μ N / (√2 - 1)` points where the average
is at least `√2 H`. -/
private theorem card_averaged_ge_le {f : ℤ → ℝ} {N m : ℕ} {p H μ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hH : 0 < H) (hfH : ∀ t, f t ≤ 2 * H)
    (hspikes : ∀ a : ℤ, (#{t ∈ Ico a (a + N) | H ≤ f t} : ℝ) ≤ μ * N) (x : ℕ → ℤ) (a : ℤ) :
    (#{t ∈ Ico a (a + N) | Real.sqrt 2 * H ≤ averaged p f x m t} : ℝ) ≤
      μ * N / (Real.sqrt 2 - 1) := by
  have hp0 : 0 ≤ p := hp₀.le
  have hp1 : p ≤ 1 := hp₁.le
  set φ : ℤ → ℝ := fun t => if H ≤ f t then 1 else 0 with hφ
  have hfle : ∀ t, f t ≤ H + H * φ t := by
    intro t
    simp only [hφ]
    split_ifs with h
    · linarith [hfH t]
    · linarith [not_le.1 h]
  have hφsum : ∀ a : ℤ, ∑ t ∈ Ico a (a + N), φ t ≤ μ * N := by
    intro a
    simpa only [hφ, Finset.sum_boole] using hspikes a
  have hsum := sum_Ico_averaged_le_of_le hp0 hp1 hφsum x m a
  have hnn : ∀ t, 0 ≤ averaged p φ x m t :=
    averaged_nonneg_of_nonneg hp0 hp1 (fun t => by simp only [hφ]; split_ifs <;> norm_num) x m
  have hpt : ∀ t ∈ {t ∈ Ico a (a + N) | Real.sqrt 2 * H ≤ averaged p f x m t},
      Real.sqrt 2 - 1 ≤ averaged p φ x m t := by
    intro t ht
    have h1 := (Finset.mem_filter.1 ht).2
    have h2 := averaged_le_averaged hp0 hp1 hfle x m t
    rw [averaged_affine] at h2
    by_contra hcon
    have : H * averaged p φ x m t < H * (Real.sqrt 2 - 1) :=
      mul_lt_mul_of_pos_left (not_le.1 hcon) hH
    linarith
  have hs : 0 < Real.sqrt 2 - 1 := by linarith [Real.one_lt_sqrt_two]
  have key : (Real.sqrt 2 - 1) *
      (#{t ∈ Ico a (a + N) | Real.sqrt 2 * H ≤ averaged p f x m t} : ℝ) ≤ μ * N := by
    calc (Real.sqrt 2 - 1) * (#{t ∈ Ico a (a + N) | Real.sqrt 2 * H ≤ averaged p f x m t} : ℝ)
        = ∑ t ∈ {t ∈ Ico a (a + N) | Real.sqrt 2 * H ≤ averaged p f x m t},
            (Real.sqrt 2 - 1) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ {t ∈ Ico a (a + N) | Real.sqrt 2 * H ≤ averaged p f x m t},
            averaged p φ x m t := sum_le_sum hpt
      _ ≤ ∑ t ∈ Ico a (a + N), averaged p φ x m t :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => hnn t)
      _ ≤ μ * N := hsum
  rw [le_div_iff₀ hs]
  linarith

/-! ### The first half of Proposition 4.10 -/

/-- The constant `C` of Proposition 4.7. -/
private noncomputable def l2UpdateC : ℝ := card_l2_update_ge.choose

/-- The constant `c` of Proposition 4.7. -/
private noncomputable def l2Updatec : ℝ := card_l2_update_ge.choose_spec.choose

private lemma l2UpdateC_pos : 0 < l2UpdateC := card_l2_update_ge.choose_spec.choose_spec.1

private lemma l2Updatec_pos : 0 < l2Updatec := card_l2_update_ge.choose_spec.choose_spec.2.1

open Classical in
private lemma l2_update_spec : ∀ (R p μ : ℝ) (N : ℕ) (g₁ g₂ : ℤ → ℝ) (j : ℤ) (l : ℕ),
      0 < R → 0 < p → p < 1 → 0 < μ → μ ≤ 1 / 64 → 1 ≤ N → N ≤ l →
      (∀ t, 0 ≤ g₁ t) → Summable g₁ → (∀ t, 0 ≤ g₂ t) → Summable g₂ →
      IsLogLipschitz (μ ^ 4) g₁ →
      (∀ a : ℤ, ∑ t ∈ Ico a (a + N), g₁ t ≤ R * N) →
      (∃ a₀ : ℤ, μ * N ≤ #{t ∈ Ico a₀ (a₀ + N) | 8 * R ≤ g₁ t}) →
      (1 - l2UpdateC * μ) * l ≤ #{y ∈ Ico j (j + l) |
        ∑' t, ((1 - p) * g₁ t + p * g₂ (t + y)) ^ 2 ≤
          (1 - p) * ∑' t, g₁ t ^ 2 + p * ∑' t, g₂ t ^ 2 -
            l2Updatec * p * (1 - p) * μ ^ 6 * R ^ 2 * N} :=
  card_l2_update_ge.choose_spec.choose_spec.2.2

open Classical in
/-- Every window of length `N` contains at most `μ N` points where `h ≥ H`. -/
private def SpikeFree (N : ℕ) (μ H : ℝ) (h : ℤ → ℝ) : Prop :=
  ∀ a : ℤ, (#{t ∈ Ico a (a + N) | H ≤ h t} : ℝ) ≤ μ * N

open Classical in
/-- The first half of the proof of Proposition 4.10: unless one of the first `m` averages is
spike free, the `ℓ₂`-norm fails to drop at many of the first `m` steps, which is unlikely. -/
private lemma card_forall_not_spikeFree_le {K N : ℕ} (B : Fin K → Finset ℤ)
    (hB : ∀ i, IsLongIntervalUnion N (B i)) {p μ Rr H : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1 / 64) (hRr : 0 < Rr) (hN : 1 ≤ N) (hH : 8 * Rr ≤ H)
    {g : ℤ → ℝ} (hg : IsProbMass g) (hgL : IsLogLipschitz (μ ^ 4) g)
    (hwin : ∀ a : ℤ, ∑ t ∈ Ico a (a + N), g t ≤ Rr * N) {m r : ℕ} (hm : m ≤ K)
    (hgap : ∑' t, g t ^ 2 < ((m : ℝ) + 1 - r) * (l2Updatec * p * (1 - p) * μ ^ 6 * Rr ^ 2 * N)) :
    (#{X ∈ Fintype.piFinset B | ∀ i ≤ m, ¬ SpikeFree N μ H (averaged p g (extZ X) i)} : ℝ) ≤
      (m.choose r : ℝ) * (l2UpdateC * μ) ^ r * #(Fintype.piFinset B) := by
  set Δ := l2Updatec * p * (1 - p) * μ ^ 6 * Rr ^ 2 * N with hΔ
  have hp0 : 0 ≤ p := hp₀.le
  have hp1 : p ≤ 1 := hp₁.le
  have hΔ0 : 0 ≤ Δ := by
    have := l2Updatec_pos
    have : 0 < 1 - p := by linarith
    positivity
  let bad : Fin K → (Fin K → ℤ) → Prop := fun i X =>
    ¬ SpikeFree N μ H (averaged p g (extZ X) i) ∧
    ¬ (∑' t, ((1 - p) * averaged p g (extZ X) i t +
          p * averaged p g (extZ X) i (t + extZ X i)) ^ 2 ≤
        (1 - p) * ∑' t, averaged p g (extZ X) i t ^ 2 +
          p * ∑' t, averaged p g (extZ X) i t ^ 2 - Δ)
  have hdep : ∀ i : Fin K, DependsOnPrefix i (bad i) := by
    intro i X Y hXY
    have hfun : averaged p g (extZ X) i = averaged p g (extZ Y) i :=
      averaged_congr p g (fun k hk => extZ_eq_of_le hXY hk.le)
    have hxi : extZ X i = extZ Y i := extZ_eq_of_le hXY le_rfl
    simp only [bad, hfun, hxi]
  set I₁ : Finset (Fin K) := univ.map (Fin.castLEEmb hm) with hI₁def
  have hI₁ : #I₁ = m := by simp [I₁]
  have hmemI₁ : ∀ i ∈ I₁, (i : ℕ) < m := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    simp
  have hcond : ∀ i ∈ I₁, ∀ X ∈ Fintype.piFinset B,
      (#{a ∈ B i | bad i (Function.update X i a)} : ℝ) ≤ l2UpdateC * μ * #(B i) := by
    intro i hi X hX
    set h := averaged p g (extZ X) i with hh
    have hfun : ∀ a, averaged p g (extZ (Function.update X i a)) i = h := fun a =>
      averaged_congr p g (fun k hk => extZ_update_of_ne X i a hk.ne)
    simp only [bad, hfun, extZ_update_self]
    by_cases hs : SpikeFree N μ H h
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ h' => h'.1 hs), Nat.cast_zero]
      exact mul_nonneg (mul_nonneg l2UpdateC_pos.le hμ₀.le) (Nat.cast_nonneg _)
    · simp only [hs, not_false_eq_true, true_and]
      have hprob := hg.averaged hp0 hp1 (extZ X) i
      have hspike : ∃ a₀ : ℤ, μ * N ≤ #{t ∈ Ico a₀ (a₀ + N) | 8 * Rr ≤ h t} := by
        simp only [SpikeFree, not_forall, not_le] at hs
        obtain ⟨a₀, ha₀⟩ := hs
        refine ⟨a₀, ha₀.le.trans ?_⟩
        exact_mod_cast card_le_card fun t ht => by
          simp only [mem_filter] at ht ⊢
          exact ⟨ht.1, hH.trans ht.2⟩
      refine card_filter_le_of_intervals (hB i) _ fun j l hl => ?_
      have hgood := l2_update_spec Rr p μ N h h j l hRr hp₀ hp₁ hμ₀ hμ₁ hN hl hprob.nonneg
        hprob.summable hprob.nonneg hprob.summable (hgL.averaged hp0 hp1 hg.nonneg _ _)
        (sum_Ico_averaged_le_of_le hp0 hp1 hwin _ _) hspike
      have hsplit := card_filter_add_card_filter_not (s := Ico j (j + l))
        (fun y => ∑' t, ((1 - p) * h t + p * h (t + y)) ^ 2 ≤
          (1 - p) * ∑' t, h t ^ 2 + p * ∑' t, h t ^ 2 - Δ)
      have hl' : #(Ico j (j + l)) = l := by simp
      rw [hl'] at hsplit
      have hsplit' : (#{y ∈ Ico j (j + l) | ∑' t, ((1 - p) * h t + p * h (t + y)) ^ 2 ≤
          (1 - p) * ∑' t, h t ^ 2 + p * ∑' t, h t ^ 2 - Δ} : ℝ) +
          #{y ∈ Ico j (j + l) | ¬ (∑' t, ((1 - p) * h t + p * h (t + y)) ^ 2 ≤
          (1 - p) * ∑' t, h t ^ 2 + p * ∑' t, h t ^ 2 - Δ)} = l := by
        exact_mod_cast hsplit
      linarith
  have htail := card_filter_many_le B bad hdep I₁ (mul_nonneg l2UpdateC_pos.le hμ₀.le)
    (fun i hi X hX => by convert hcond i hi X hX) r
  rw [hI₁] at htail
  refine le_trans ?_ htail
  gcongr with X _
  intro hXall
  by_contra hlt
  rw [not_le] at hlt
  set x := extZ X with hx
  let a : ℕ → ℝ := fun i => ∑' t, averaged p g x i t ^ 2
  have hsq : ∀ i, Summable fun t => averaged p g x i t ^ 2 := fun i =>
    (hg.averaged hp0 hp1 x i).summable_sq
  have hmono : ∀ i, a (i + 1) ≤ a i := fun i => tsum_sq_step_le (hsq i) hp0 hp1 (x i)
  set T : Finset ℕ := ({i ∈ I₁ | ¬ bad i X}).map Fin.valEmbedding with hTdef
  have hT : ∀ i ∈ T, a (i + 1) ≤ a i - Δ ∧ i < m := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    rw [mem_filter] at hj
    have hjm := hmemI₁ j hj.1
    have hns := hXall j hjm.le
    have hgood : ¬ ¬ (_ ≤ _) := fun h' => hj.2 ⟨hns, h'⟩
    rw [not_not] at hgood
    refine ⟨?_, hjm⟩
    change ∑' t, ((1 - p) * averaged p g x j t + p * averaged p g x j (t + x j)) ^ 2 ≤
      ∑' t, averaged p g x j t ^ 2 - Δ
    have hgood' : ∑' t, ((1 - p) * averaged p g x j t + p * averaged p g x j (t + x j)) ^ 2 ≤
        (1 - p) * ∑' t, averaged p g x j t ^ 2 + p * ∑' t, averaged p g x j t ^ 2 - Δ := hgood
    linarith
  have hTcard : (m : ℝ) + 1 - r ≤ #T := by
    have h1 := card_filter_add_card_filter_not (s := I₁) (fun i => bad i X)
    rw [hI₁] at h1
    have h2 : #T = #({i ∈ I₁ | ¬ bad i X}) := card_map _
    have hlt' : #({i ∈ I₁ | bad i X}) < r := by convert hlt
    have h3 : m + 1 ≤ #T + r := by omega
    have : ((m + 1 : ℕ) : ℝ) ≤ ((#T + r : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at this
    linarith
  have htel := le_sub_card_mul_of_steps hmono hT
  have ha0 : a 0 = ∑' t, g t ^ 2 := rfl
  have ham : 0 ≤ a m := tsum_nonneg fun t => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hTcard hΔ0]

/-! ### The second half of Proposition 4.10 -/

/-- The point `s_{m+j}` of the paper: start at `s₀`, and at step `m + j` move by `-x (m + j)`
when `w (m + j)` holds. -/
private def pathPt (m : ℕ) (s₀ : ℤ) (w : ℕ → Bool) (x : ℕ → ℤ) : ℕ → ℤ
  | 0 => s₀
  | j + 1 => pathPt m s₀ w x j - (if w (m + j) then x (m + j) else 0)

/-- The second point inspected at a step of the path. -/
private def otherPt (s : ℤ) (b : Bool) (y : ℤ) : ℤ := if b then s - y else s + y

private lemma pathPt_congr {m : ℕ} {s₀ : ℤ} {w w' : ℕ → Bool} {x x' : ℕ → ℤ} {j : ℕ}
    (hw : ∀ j' < j, w (m + j') = w' (m + j')) (hx : ∀ j' < j, x (m + j') = x' (m + j')) :
    pathPt m s₀ w x j = pathPt m s₀ w' x' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [pathPt]
    rw [ih (fun j' hj' => hw j' (by omega)) (fun j' hj' => hx j' (by omega)), hw j (by omega),
      hx j (by omega)]

/-- **The backward path.** If the average after `m + k` steps exceeds `c` at `t`, there is a
path of length `k` ending at `t`, starting at a point where the average after `m` steps
exceeds `c`, all of whose inspected points carry a value at least `√2 H`. -/
private lemma exists_path {p H c : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {f : ℤ → ℝ} (x : ℕ → ℤ)
    (m : ℕ) (hle : ∀ i t, averaged p f x i t ≤ 2 * H)
    (hc₁ : (1 - p) * (Real.sqrt 2 * H) + p * (2 * H) ≤ c)
    (hc₂ : (1 - p) * (2 * H) + p * (Real.sqrt 2 * H) ≤ c) :
    ∀ (k : ℕ) (t : ℤ), c < averaged p f x (m + k) t →
      ∃ (s₀ : ℤ) (w : ℕ → Bool), c < averaged p f x m s₀ ∧ pathPt m s₀ w x k = t ∧
        ∀ j < k, Real.sqrt 2 * H ≤
          averaged p f x (m + j) (otherPt (pathPt m s₀ w x j) (w (m + j)) (x (m + j))) := by
  intro k
  induction k with
  | zero =>
    intro t ht
    exact ⟨t, fun _ => false, ht, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro t ht
    set A := averaged p f x (m + k) t with hA
    set B := averaged p f x (m + k) (t + x (m + k)) with hB
    have hsplit : averaged p f x (m + (k + 1)) t = (1 - p) * A + p * B := rfl
    rw [hsplit] at ht
    have hq : 0 ≤ 1 - p := sub_nonneg.2 hp₁
    have hA2 : Real.sqrt 2 * H ≤ A := by
      by_contra hlt
      nlinarith [mul_le_mul_of_nonneg_left (not_le.1 hlt).le hq,
        mul_le_mul_of_nonneg_left (hle (m + k) (t + x (m + k))) hp₀]
    have hB2 : Real.sqrt 2 * H ≤ B := by
      by_contra hlt
      nlinarith [mul_le_mul_of_nonneg_left (not_le.1 hlt).le hp₀,
        mul_le_mul_of_nonneg_left (hle (m + k) t) hq]
    set b : Bool := decide (A ≤ B) with hb
    set t' : ℤ := if b then t + x (m + k) else t with ht'
    have hct' : c < averaged p f x (m + k) t' := by
      by_cases hAB : A ≤ B
      · have : t' = t + x (m + k) := by simp [ht', hb, hAB]
        rw [this, ← hB]
        nlinarith [mul_le_mul_of_nonneg_left hAB hq]
      · have : t' = t := by simp [ht', hb, hAB]
        rw [this, ← hA]
        nlinarith [mul_le_mul_of_nonneg_left (not_le.1 hAB).le hp₀]
    obtain ⟨s₀, w, hs₀, hend, hpath⟩ := ih t' hct'
    set w' : ℕ → Bool := fun j => if j = m + k then b else w j with hw'
    have hagree : ∀ j ≤ k, pathPt m s₀ w' x j = pathPt m s₀ w x j := fun j hj =>
      pathPt_congr (fun j' hj' => by simp [hw', show j' ≠ k by omega]) (fun _ _ => rfl)
    have hw'k : w' (m + k) = b := by simp [hw']
    refine ⟨s₀, w', hs₀, ?_, ?_⟩
    · change pathPt m s₀ w' x k - (if w' (m + k) then x (m + k) else 0) = t
      rw [hagree k le_rfl, hend, hw'k]
      cases hbv : b <;> simp [ht', hbv]
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [hagree j hj.le]
        have : w' (m + j) = w (m + j) := by simp [hw', show j ≠ k by omega]
        rw [this]
        exact hpath j hj
      · rw [hagree j le_rfl, hend, hw'k]
        cases hbv : b
        · simp only [ht', hbv, otherPt]
          simpa using hB2
        · simp only [ht', hbv, otherPt]
          simpa using hA2

open Classical in
/-- The finite set of points where `h` exceeds `c` (empty if that set is infinite). -/
private noncomputable def upperFinset (c : ℝ) (h : ℤ → ℝ) : Finset ℤ :=
  if hfin : {s | c < h s}.Finite then hfin.toFinset else ∅

/-- The `k`-th point of `upperFinset c h`. -/
private noncomputable def upperPt (c : ℝ) (h : ℤ → ℝ) (k : ℕ) : ℤ :=
  (upperFinset c h).toList.getD k 0

private lemma mem_upperFinset {c : ℝ} {h : ℤ → ℝ} (hs : Summable h) (hc : 0 < c) {s : ℤ}
    (hcs : c < h s) : s ∈ upperFinset c h := by
  have hfin : {s | c < h s}.Finite := by
    have h2 : ∀ᶠ t in Filter.cofinite, h t < c :=
      hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
    have := Filter.eventually_cofinite.1 h2
    simp only [not_lt] at this
    exact this.subset fun t ht => le_of_lt ht
  simp only [upperFinset, hfin, dite_true, Set.Finite.mem_toFinset]
  exact hcs

private lemma card_upperFinset_le {c : ℝ} {h : ℤ → ℝ} (hpm : IsProbMass h) (hc : 0 < c) :
    (#(upperFinset c h) : ℝ) ≤ 1 / c := by
  rw [le_div_iff₀ hc]
  unfold upperFinset
  split_ifs with hfin
  · calc (#hfin.toFinset : ℝ) * c = ∑ s ∈ hfin.toFinset, c := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ hfin.toFinset, h s := sum_le_sum fun s hs =>
          ((Set.Finite.mem_toFinset hfin).1 hs).le
      _ ≤ ∑' s, h s := hpm.summable.sum_le_tsum _ fun s _ => hpm.nonneg s
      _ = 1 := hpm.tsum_eq_one
  · simp

private lemma exists_upperPt_eq {c : ℝ} {h : ℤ → ℝ} {s : ℤ} (hs : s ∈ upperFinset c h) :
    ∃ k < #(upperFinset c h), upperPt c h k = s := by
  obtain ⟨k, hk, hks⟩ := List.mem_iff_getElem.1 (mem_toList.2 hs)
  refine ⟨k, by simpa using hk, ?_⟩
  rw [upperPt, List.getD_eq_getElem _ _ hk, hks]

open Classical in
/-- Window bounds for `Q` transfer to `y ↦ Q (otherPt s b y)`. -/
private lemma windows_otherPt {Q : ℤ → Prop} {N : ℕ} {β : ℝ}
    (hQ : ∀ a : ℤ, (#{t ∈ Ico a (a + N) | Q t} : ℝ) ≤ β * N) (s : ℤ) (b : Bool) (a : ℤ) :
    (#{y ∈ Ico a (a + N) | Q (otherPt s b y)} : ℝ) ≤ β * N := by
  cases b
  · refine le_trans ?_ (hQ (s + a))
    refine Nat.cast_le.2 (card_le_card_of_injOn (fun y => s + y) ?_ ?_)
    · intro y hy
      rw [mem_coe, mem_filter, mem_Ico] at hy
      rw [mem_coe, mem_filter, mem_Ico]
      dsimp only
      obtain ⟨⟨h1, h2⟩, h3⟩ := hy
      exact ⟨⟨by omega, by omega⟩, by simpa [otherPt] using h3⟩
    · intro y₁ _ y₂ _ h
      simpa using h
  · refine le_trans ?_ (hQ (s - a - N + 1))
    refine Nat.cast_le.2 (card_le_card_of_injOn (fun y => s - y) ?_ ?_)
    · intro y hy
      rw [mem_coe, mem_filter, mem_Ico] at hy
      rw [mem_coe, mem_filter, mem_Ico]
      dsimp only
      obtain ⟨⟨h1, h2⟩, h3⟩ := hy
      exact ⟨⟨by omega, by omega⟩, by simpa [otherPt] using h3⟩
    · intro y₁ _ y₂ _ h
      simpa using h

open Classical in
/-- Window bounds on a set imply a density bound on every interval of length at least `N`. -/
private lemma card_filter_Ico_le_of_windows {Q : ℤ → Prop} {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (hN : 1 ≤ N) (hQ : ∀ a : ℤ, (#{t ∈ Ico a (a + N) | Q t} : ℝ) ≤ β * N) (j : ℤ) (l : ℕ)
    (hl : N ≤ l) : (#{t ∈ Ico j (j + l) | Q t} : ℝ) ≤ 2 * β * l := by
  have hblocks : ∀ q : ℕ, (#{t ∈ Ico j (j + q * N) | Q t} : ℝ) ≤ q * (β * N) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Ico j (j + ((q + 1 : ℕ) : ℤ) * N) =
          Ico j (j + (q : ℤ) * N) ∪ Ico (j + (q : ℤ) * N) (j + (q : ℤ) * N + N) := by
        rw [Ico_union_Ico_eq_Ico (by nlinarith) (by linarith)]
        push_cast
        ring_nf
      rw [hsplit, filter_union]
      calc (#({t ∈ Ico j (j + (q : ℤ) * N) | Q t} ∪
              {t ∈ Ico (j + (q : ℤ) * N) (j + (q : ℤ) * N + N) | Q t}) : ℝ)
          ≤ #{t ∈ Ico j (j + (q : ℤ) * N) | Q t} +
              #{t ∈ Ico (j + (q : ℤ) * N) (j + (q : ℤ) * N + N) | Q t} := by
            exact_mod_cast card_union_le _ _
        _ ≤ q * (β * N) + β * N := add_le_add ih (hQ _)
        _ = ((q + 1 : ℕ) : ℝ) * (β * N) := by push_cast; ring
  have hN0 : 0 < N := hN
  set q := l / N + 1 with hq
  have hlt : l < N * q := Nat.lt_mul_div_succ l hN0
  have hle : q * N ≤ 2 * l := by
    have := Nat.div_mul_le_self l N
    rw [hq, add_mul, one_mul]
    omega
  have hsub : {t ∈ Ico j (j + l) | Q t} ⊆ {t ∈ Ico j (j + (q : ℤ) * N) | Q t} := by
    refine monotone_filter_left _ (Ico_subset_Ico_right ?_)
    have : (l : ℤ) ≤ (q : ℤ) * N := by exact_mod_cast (by nlinarith : l ≤ q * N)
    linarith
  calc (#{t ∈ Ico j (j + l) | Q t} : ℝ) ≤ #{t ∈ Ico j (j + (q : ℤ) * N) | Q t} := by
        exact_mod_cast card_le_card hsub
    _ ≤ q * (β * N) := hblocks q
    _ = β * ((q * N : ℕ) : ℝ) := by push_cast; ring
    _ ≤ β * ((2 * l : ℕ) : ℝ) := by gcongr
    _ = 2 * β * l := by push_cast; ring

/-- `v` extended by `false` to a sequence. -/
private def extB {K : ℕ} (v : Fin K → Bool) : ℕ → Bool :=
  fun j => if h : j < K then v ⟨j, h⟩ else false

/-- The event of the second half of the proof at coordinate `i`: the window bound at level
`√2 H` holds after `i` steps, and the point inspected at step `i` of the path that starts at
`upperPt c (averaged p g (extZ X) m) k` and moves in the directions `v` carries a value at least
`√2 H`. -/
private def PathEvent (p : ℝ) (g : ℤ → ℝ) (N : ℕ) (μ H c : ℝ) (m k : ℕ) {K : ℕ}
    (v : Fin K → Bool) (i : Fin K) (X : Fin K → ℤ) : Prop :=
  m ≤ (i : ℕ) ∧ SpikeFree N (3 * μ) (Real.sqrt 2 * H) (averaged p g (extZ X) i) ∧
    Real.sqrt 2 * H ≤ averaged p g (extZ X) i
      (otherPt (pathPt m (upperPt c (averaged p g (extZ X) m) k) (extB v) (extZ X) (i - m))
        (extB v i) (extZ X i))

private lemma pathEvent_dependsOnPrefix (p : ℝ) (g : ℤ → ℝ) (N : ℕ) (μ H c : ℝ) (m k : ℕ)
    {K : ℕ} (v : Fin K → Bool) (i : Fin K) :
    DependsOnPrefix i (PathEvent p g N μ H c m k v i) := by
  intro X Y hXY
  unfold PathEvent
  by_cases hm : m ≤ (i : ℕ)
  · have hx : ∀ k' ≤ (i : ℕ), extZ X k' = extZ Y k' := fun k' hk => extZ_eq_of_le hXY hk
    have hi : averaged p g (extZ X) i = averaged p g (extZ Y) i :=
      averaged_congr p g fun k' hk => hx k' hk.le
    have hmf : averaged p g (extZ X) m = averaged p g (extZ Y) m :=
      averaged_congr p g fun k' hk => hx k' (by omega)
    have hpath : pathPt m (upperPt c (averaged p g (extZ X) m) k) (extB v) (extZ X) (i - m) =
        pathPt m (upperPt c (averaged p g (extZ Y) m) k) (extB v) (extZ Y) (i - m) := by
      rw [hmf]
      exact pathPt_congr (fun _ _ => rfl) fun j' hj' => hx _ (by omega)
    rw [hi, hpath, hx i le_rfl]
  · simp [hm]

open Classical in
/-- Sequential counting for the path events: each has conditional probability at most `6 μ`. -/
private lemma card_forall_pathEvent_le {K N : ℕ} (B : Fin K → Finset ℤ)
    (hB : ∀ i, IsLongIntervalUnion N (B i)) (p : ℝ) (g : ℤ → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hN : 1 ≤ N) (H c : ℝ) (m k : ℕ) (v : Fin K → Bool) (I : Finset (Fin K)) :
    (#{X ∈ Fintype.piFinset B | ∀ i ∈ I, PathEvent p g N μ H c m k v i X} : ℝ) ≤
      (6 * μ) ^ #I * #(Fintype.piFinset B) := by
  refine card_filter_forall_le B _ (pathEvent_dependsOnPrefix p g N μ H c m k v) I
    (by positivity) ?_
  intro i _ X _
  have hx : ∀ a, ∀ k' < (i : ℕ), extZ (Function.update X i a) k' = extZ X k' :=
    fun a k' hk => extZ_update_of_ne X i a hk.ne
  have hfi : ∀ a, averaged p g (extZ (Function.update X i a)) i = averaged p g (extZ X) i :=
    fun a => averaged_congr p g fun k' hk => hx a k' hk
  by_cases hm : m ≤ (i : ℕ)
  · have hfm : ∀ a, averaged p g (extZ (Function.update X i a)) m = averaged p g (extZ X) m :=
      fun a => averaged_congr p g fun k' hk => hx a k' (by omega)
    have hpath : ∀ a, pathPt m (upperPt c (averaged p g (extZ (Function.update X i a)) m) k)
        (extB v) (extZ (Function.update X i a)) (i - m) =
        pathPt m (upperPt c (averaged p g (extZ X) m) k) (extB v) (extZ X) (i - m) := by
      intro a
      rw [hfm a]
      exact pathPt_congr (fun _ _ => rfl) fun j' hj' => hx a _ (by omega)
    simp only [PathEvent, hfi, hpath, extZ_update_self, hm, true_and]
    by_cases hs : SpikeFree N (3 * μ) (Real.sqrt 2 * H) (averaged p g (extZ X) i)
    · simp only [hs, true_and]
      refine card_filter_le_of_intervals (hB i) _ fun j l hl => ?_
      have := card_filter_Ico_le_of_windows (by positivity : 0 ≤ 3 * μ) hN
        (windows_otherPt hs
          (pathPt m (upperPt c (averaged p g (extZ X) m) k) (extB v) (extZ X) (i - m))
          (extB v i)) j l hl
      convert this using 1
      ring
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ h' => hs h'.1), Nat.cast_zero]
      positivity
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ h' => hm h'.1), Nat.cast_zero]
    positivity

private lemma inv_sqrt_two_sub_one_le_three : 1 / (Real.sqrt 2 - 1) ≤ 3 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  have h1 : 0 < Real.sqrt 2 - 1 := by linarith [Real.one_lt_sqrt_two]
  rw [div_le_iff₀ h1]
  nlinarith

open Classical in
/-- The second half of the proof of Proposition 4.10: if some of the first `m` averages is
spike free, the average after `K ≥ 2 m` steps exceeds `c` only with small probability. -/
private lemma card_spikeFree_and_large_le {K N : ℕ} (B : Fin K → Finset ℤ)
    (hB : ∀ i, IsLongIntervalUnion N (B i)) {p μ H c : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hμ : 0 ≤ μ) (hN : 1 ≤ N) (hH : 0 < H) {g : ℤ → ℝ} (hg : IsProbMass g)
    (hgH : ∀ t, g t ≤ 2 * H) (hc : 0 < c)
    (hc₁ : (1 - p) * (Real.sqrt 2 * H) + p * (2 * H) ≤ c)
    (hc₂ : (1 - p) * (2 * H) + p * (Real.sqrt 2 * H) ≤ c) {m : ℕ} (h2m : 2 * m ≤ K) :
    (#{X ∈ Fintype.piFinset B | (∃ i ≤ m, SpikeFree N μ H (averaged p g (extZ X) i)) ∧
        ∃ t, c < averaged p g (extZ X) K t} : ℝ) ≤
      ⌊1 / c⌋₊ * 2 ^ K * (6 * μ) ^ m * #(Fintype.piFinset B) := by
  have hp0 : 0 ≤ p := hp₀.le
  have hp1 : p ≤ 1 := hp₁.le
  let e : Fin m ↪ Fin K := ⟨fun j => ⟨m + j, by omega⟩, fun j₁ j₂ h => by
    ext
    simpa using congrArg Fin.val h⟩
  set I₂ : Finset (Fin K) := univ.map e with hI₂def
  have hI₂ : #I₂ = m := by simp [I₂]
  have hmemI₂ : ∀ i ∈ I₂, m ≤ (i : ℕ) ∧ (i : ℕ) < 2 * m := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    have hj := j.isLt
    change m ≤ m + (j : ℕ) ∧ m + (j : ℕ) < 2 * m
    omega
  have hle : ∀ (x : ℕ → ℤ) i t, averaged p g x i t ≤ 2 * H := fun x i t =>
    averaged_le_of_le_at hp0 hp1 (i := 0) hgH (Nat.zero_le i) t
  have hcover : {X ∈ Fintype.piFinset B | (∃ i ≤ m, SpikeFree N μ H (averaged p g (extZ X) i)) ∧
      ∃ t, c < averaged p g (extZ X) K t} ⊆
      ((range ⌊1 / c⌋₊) ×ˢ (univ : Finset (Fin K → Bool))).biUnion fun kv =>
        {X ∈ Fintype.piFinset B | ∀ i ∈ I₂, PathEvent p g N μ H c m kv.1 kv.2 i X} := by
    intro X hX
    rw [mem_filter] at hX
    obtain ⟨hXA, ⟨i₀, hi₀, hspk⟩, t, ht⟩ := hX
    set x := extZ X with hxdef
    have hwin : ∀ i, m ≤ i → SpikeFree N (3 * μ) (Real.sqrt 2 * H) (averaged p g x i) := by
      intro i hi a
      have h411 := card_averaged_ge_le hp₀ hp₁ hH (hle x i₀) hspk (fun j => x (i₀ + j)) a
        (m := i - i₀)
      have heq : averaged p g x i =
          averaged p (averaged p g x i₀) (fun j => x (i₀ + j)) (i - i₀) := by
        rw [← averaged_add, Nat.add_sub_cancel' (by omega)]
      rw [heq]
      refine h411.trans ?_
      have h3 := inv_sqrt_two_sub_one_le_three
      have hμN : 0 ≤ μ * N := by positivity
      calc μ * N / (Real.sqrt 2 - 1) = μ * N * (1 / (Real.sqrt 2 - 1)) := by ring
        _ ≤ μ * N * 3 := mul_le_mul_of_nonneg_left h3 hμN
        _ = 3 * μ * N := by ring
    have h2 : ∃ t', c < averaged p g x (m + m) t' := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      have := averaged_le_of_le_at hp0 hp1 hcon (by omega : m + m ≤ K) t
      linarith
    obtain ⟨t', ht'⟩ := h2
    obtain ⟨s₀, w, hs₀, -, hpath⟩ := exists_path hp0 hp1 x m (hle x) hc₁ hc₂ m t' ht'
    have hmem := mem_upperFinset (hg.averaged hp0 hp1 x m).summable hc hs₀
    obtain ⟨k, hk, hks⟩ := exists_upperPt_eq hmem
    have hkc : k < ⌊1 / c⌋₊ :=
      lt_of_lt_of_le hk (Nat.le_floor (card_upperFinset_le (hg.averaged hp0 hp1 x m) hc))
    rw [mem_biUnion]
    refine ⟨(k, fun i => w i), mem_product.2 ⟨mem_range.2 hkc, mem_univ _⟩,
      mem_filter.2 ⟨hXA, ?_⟩⟩
    intro i hi
    obtain ⟨hmi, hi2m⟩ := hmemI₂ i hi
    refine ⟨hmi, hwin i hmi, ?_⟩
    have hext : ∀ j < K, extB (fun i : Fin K => w i) j = w j := fun j hj => by simp [extB, hj]
    have hpatheq : pathPt m (upperPt c (averaged p g x m) k) (extB fun i : Fin K => w i) x
        (i - m) = pathPt m s₀ w x (i - m) := by
      rw [hks]
      exact pathPt_congr (fun j' hj' => hext _ (by omega)) fun _ _ => rfl
    have := hpath (i - m) (by omega)
    rw [show m + (i - m) = (i : ℕ) by omega] at this
    change Real.sqrt 2 * H ≤ averaged p g x i
      (otherPt (pathPt m (upperPt c (averaged p g x m) k) (extB fun i : Fin K => w i) x (i - m))
        (extB (fun i : Fin K => w i) i) (x i))
    rw [hpatheq, hext i i.isLt]
    exact this
  calc (#{X ∈ Fintype.piFinset B | (∃ i ≤ m, SpikeFree N μ H (averaged p g (extZ X) i)) ∧
          ∃ t, c < averaged p g (extZ X) K t} : ℝ)
      ≤ #(((range ⌊1 / c⌋₊) ×ˢ (univ : Finset (Fin K → Bool))).biUnion fun kv =>
          {X ∈ Fintype.piFinset B | ∀ i ∈ I₂, PathEvent p g N μ H c m kv.1 kv.2 i X}) := by
        exact_mod_cast card_le_card hcover
    _ ≤ ∑ kv ∈ (range ⌊1 / c⌋₊) ×ˢ (univ : Finset (Fin K → Bool)),
          (#{X ∈ Fintype.piFinset B | ∀ i ∈ I₂, PathEvent p g N μ H c m kv.1 kv.2 i X} : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ kv ∈ (range ⌊1 / c⌋₊) ×ˢ (univ : Finset (Fin K → Bool)),
          (6 * μ) ^ m * (#(Fintype.piFinset B) : ℝ) := by
        refine sum_le_sum fun kv _ => ?_
        have := card_forall_pathEvent_le B hB p g hμ hN H c m kv.1 kv.2 I₂
        rwa [hI₂] at this
    _ = ⌊1 / c⌋₊ * 2 ^ K * (6 * μ) ^ m * #(Fintype.piFinset B) := by
        rw [sum_const, card_product, card_range, card_univ, nsmul_eq_mul]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        ring

/-! ### Arithmetic for Proposition 4.10 -/

private lemma div_sqrt_two_eq (p : ℝ) : p / Real.sqrt 2 = p * Real.sqrt 2 / 2 := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [div_eq_div_iff (by positivity) (by norm_num), mul_assoc, hs2]

/-- The threshold `(p √2 + 2 (1 - p)) H` dominates both one-sided averages of `√2 H` and
`2 H`. -/
private lemma threshold_bounds {p H : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hH : 0 < H) :
    0 < (p * Real.sqrt 2 + 2 * (1 - p)) * H ∧
    (1 - p) * (Real.sqrt 2 * H) + p * (2 * H) ≤ (p * Real.sqrt 2 + 2 * (1 - p)) * H ∧
    (1 - p) * (2 * H) + p * (Real.sqrt 2 * H) ≤ (p * Real.sqrt 2 + 2 * (1 - p)) * H := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 2
  have hs2le : Real.sqrt 2 ≤ 2 := by nlinarith
  have hq : 0 < 1 - p := by linarith
  refine ⟨by positivity, ?_, by linarith⟩
  have := mul_nonneg (mul_nonneg (sub_nonneg.2 hs2le) (by linarith : 0 ≤ 1 - 2 * p)) hH.le
  nlinarith

private lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith⟩

/-- The number of starting points in the second half is at most `n e^n`. -/
private lemma floor_inv_threshold_le {n N : ℕ} {p L : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hL : 16 ≤ L) (hN : (0 : ℝ) < N) (hN2 : (N : ℝ) ≤ 2 ^ n) (hn : 1 ≤ (n : ℝ)) :
    (⌊1 / ((p / Real.sqrt 2 + 1 - p) * L / (N * Real.sqrt n))⌋₊ : ℝ) ≤ n * Real.exp n := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hsqn := sqrt_le_self_of_one_le hn
  have hq : 1 / 2 ≤ p / Real.sqrt 2 + 1 - p := by
    have : 0 ≤ p / Real.sqrt 2 := by positivity
    linarith
  have hqpos : 0 < p / Real.sqrt 2 + 1 - p := by linarith
  have hLpos : 0 < L := by linarith
  have h1 := Nat.floor_le (show 0 ≤ 1 / ((p / Real.sqrt 2 + 1 - p) * L / (N * Real.sqrt n)) by
    positivity)
  have h2 : 1 / ((p / Real.sqrt 2 + 1 - p) * L / (N * Real.sqrt n)) ≤ 2 * N * Real.sqrt n / L := by
    rw [one_div_div, div_le_div_iff₀ (by positivity) hLpos]
    have := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ L)
    nlinarith [mul_pos hN hsq]
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2n : (2 : ℝ) ^ n ≤ Real.exp n := by
    calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2e n
      _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
  have h3 : 2 * N * Real.sqrt n / L ≤ n * Real.exp n := by
    rw [div_le_iff₀ hLpos]
    have hNe : (N : ℝ) ≤ Real.exp n := hN2.trans h2n
    have h4 : N * Real.sqrt n ≤ Real.exp n * n := mul_le_mul hNe hsqn hsq.le (Real.exp_pos _).le
    have h5 : 0 ≤ Real.exp n * n := by positivity
    nlinarith
  linarith

/-- The final estimate of Proposition 4.10. -/
private lemma refinement_final_bound {n m r K : ℕ} {M T ε μ C F : ℝ} (hM : 0 ≤ M)
    (hT : T * ε = 16 * (M + 1)) (hT0 : 0 ≤ T) (hCμ0 : 0 ≤ C * μ) (hμ : 0 ≤ μ)
    (hCμ : C * μ ≤ Real.exp (-T)) (h6μ : 6 * μ ≤ Real.exp (-T)) (hm4 : ε * n / 4 ≤ m)
    (hr : (m : ℝ) / 2 ≤ r) (hmn : m ≤ n) (hKn : K ≤ n)
    (hF : F ≤ n * Real.exp n) :
    (m.choose r : ℝ) * (C * μ) ^ r + F * 2 ^ K * (6 * μ) ^ m ≤ Real.exp (-(M * n)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2n : ∀ k : ℕ, k ≤ n → (2 : ℝ) ^ k ≤ Real.exp n := by
    intro k hk
    calc (2 : ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk
      _ ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2e n
      _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
  have hMn : 0 ≤ M * n := mul_nonneg hM hn0
  have hb1 : (m.choose r : ℝ) * (C * μ) ^ r ≤ Real.exp (-(M * n) - n) := by
    have hch : (m.choose r : ℝ) ≤ Real.exp n := by
      calc (m.choose r : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.choose_le_two_pow m r
        _ ≤ Real.exp n := h2n m hmn
    have hpow : (C * μ) ^ r ≤ Real.exp (-(2 * (M + 1) * n)) := by
      calc (C * μ) ^ r ≤ Real.exp (-T) ^ r := pow_le_pow_left₀ hCμ0 hCμ r
        _ = Real.exp (r * (-T)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-(2 * (M + 1) * n)) := by
          apply Real.exp_le_exp.2
          have h1 : ε * n / 8 * T ≤ r * T := mul_le_mul_of_nonneg_right (by linarith) hT0
          have h2 : ε * n / 8 * T = 2 * (M + 1) * n := by linear_combination (n : ℝ) / 8 * hT
          linarith
    calc (m.choose r : ℝ) * (C * μ) ^ r ≤ Real.exp n * Real.exp (-(2 * (M + 1) * n)) :=
          mul_le_mul hch hpow (by positivity) (by positivity)
      _ = Real.exp (n + -(2 * (M + 1) * n)) := by rw [Real.exp_add]
      _ ≤ Real.exp (-(M * n) - n) := Real.exp_le_exp.2 (by linarith)
  have hb2 : F * 2 ^ K * (6 * μ) ^ m ≤ n * Real.exp (-(M * n) - n) := by
    have hpow : (6 * μ) ^ m ≤ Real.exp (-(4 * (M + 1) * n)) := by
      calc (6 * μ) ^ m ≤ Real.exp (-T) ^ m := pow_le_pow_left₀ (by positivity) h6μ m
        _ = Real.exp (m * (-T)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-(4 * (M + 1) * n)) := by
          apply Real.exp_le_exp.2
          have h1 : ε * n / 4 * T ≤ m * T := mul_le_mul_of_nonneg_right hm4 hT0
          have h2 : ε * n / 4 * T = 4 * (M + 1) * n := by linear_combination (n : ℝ) / 4 * hT
          linarith
    have h2K : (2 : ℝ) ^ K ≤ Real.exp n := h2n K hKn
    calc F * 2 ^ K * (6 * μ) ^ m
        ≤ n * Real.exp n * Real.exp n * Real.exp (-(4 * (M + 1) * n)) := by
          gcongr
      _ = n * Real.exp (n + n + -(4 * (M + 1) * n)) := by rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ n * Real.exp (-(M * n) - n) := by
          gcongr
          linarith
  have h1 : (1 + n) * Real.exp (-(M * n) - n) ≤ Real.exp (-(M * n)) := by
    rw [Real.exp_sub, mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
    have h2 : 1 + (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le |>.trans_eq (mul_comm _ _)
  nlinarith

/-- The `ℓ₂`-norm of a preprocessed `g` is smaller than `m / 2` drops of Proposition 4.7. -/
private lemma tsum_sq_lt_drops {g : ℤ → ℝ} (hg : IsProbMass g) {n N m r : ℕ}
    {L L₀ R ε X₀ Z : ℝ} (hN : (0 : ℝ) < N) (hn : 1 ≤ (n : ℝ)) (hR : 0 < R) (hε : 0 < ε)
    (hgL : ∀ t, g t ≤ L / (N * Real.sqrt n)) (hLL₀ : L ≤ L₀) (hX₀ : 0 < X₀)
    (hZ : Z * R ^ 2 = X₀) (hgap : 8 * L₀ < ε * X₀ * Real.sqrt n)
    (hmr : ε * n / 8 ≤ (m : ℝ) + 1 - r) :
    ∑' t, g t ^ 2 < ((m : ℝ) + 1 - r) * (Z * (R / (N * Real.sqrt n)) ^ 2 * N) := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hNs : 0 < N * Real.sqrt n := by positivity
  have hsq2 : ∑' t, g t ^ 2 ≤ L / (N * Real.sqrt n) := by
    calc ∑' t, g t ^ 2 ≤ ∑' t, L / (N * Real.sqrt n) * g t :=
          Summable.tsum_le_tsum (fun t => by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hgL t) (hg.nonneg t)) hg.summable_sq
            (hg.summable.mul_left _)
      _ = L / (N * Real.sqrt n) := by rw [tsum_mul_left, hg.tsum_eq_one, mul_one]
  have hΔ : Z * (R / (N * Real.sqrt n)) ^ 2 * N = X₀ / (N * n) := by
    rw [← hZ]
    field_simp
    rw [Real.sq_sqrt (by linarith)]
  rw [hΔ]
  have hlow : ε * X₀ / (8 * N) ≤ ((m : ℝ) + 1 - r) * (X₀ / (N * n)) := by
    calc ε * X₀ / (8 * N) = ε * n / 8 * (X₀ / (N * n)) := by field_simp
      _ ≤ ((m : ℝ) + 1 - r) * (X₀ / (N * n)) :=
        mul_le_mul_of_nonneg_right hmr (by positivity)
  have hup : L / (N * Real.sqrt n) < ε * X₀ / (8 * N) := by
    rw [div_lt_div_iff₀ hNs (by positivity)]
    have h1 : L * (8 * N) ≤ L₀ * (8 * N) := mul_le_mul_of_nonneg_right hLL₀ (by positivity)
    have h2 : L₀ * (8 * N) < ε * X₀ * Real.sqrt n * N := by nlinarith
    nlinarith
  linarith

open Classical in
/-- **Proposition 4.10 of the paper** (refinement). Let `p ∈ (0, 1/2]`, `ε ∈ (0, 1)`, `R ≥ 1`,
`L₀ ≥ 16 R` and `M ≥ 1`. There are `n₀` and `η ∈ (0, 1)` such that the following holds for
`L ∈ [16 R, L₀]`, `n ≥ n₀` and `1 ≤ N ≤ 2ⁿ`. Let `g` be a probability mass function on `ℤ` such
that `log₂ g` is `η`-Lipschitz, every window of length `N` carries mass at most `R / √n`, and
`g ≤ L / (N √n)`, and let the coordinates of `X` range over finite disjoint unions of integer
intervals of cardinality at least `N`. Then `⌊ε n⌋` averaging steps along `X` keep the `ℓ∞`-norm
at most `(p / √2 + 1 - p) L / (N √n)`, except on a fraction `exp (-M n)` of the product set. -/
theorem card_refinement_le {p ε R L₀ M : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (hR : 1 ≤ R) (hL₀ : 16 * R ≤ L₀) (hM : 1 ≤ M) :
    ∃ n₀ : ℕ, ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (L : ℝ) (n N : ℕ) (g : ℤ → ℝ)
      (B : Fin ⌊ε * n⌋₊ → Finset ℤ), 16 * R ≤ L → L ≤ L₀ → n₀ ≤ n → 1 ≤ N →
      (N : ℝ) ≤ 2 ^ n → IsProbMass g → IsLogLipschitz η g →
      (∀ a : ℤ, ∑ t ∈ Ico a (a + N), g t ≤ R / Real.sqrt n) →
      (∀ t, g t ≤ L / (N * Real.sqrt n)) → (∀ i, IsLongIntervalUnion N (B i)) →
      (#{X ∈ Fintype.piFinset B | ∃ t, (p / Real.sqrt 2 + 1 - p) * L / (N * Real.sqrt n) <
          averaged p g (extZ X) ⌊ε * n⌋₊ t} : ℝ) ≤
        Real.exp (-(M * n)) * #(Fintype.piFinset B) := by
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ T * ε = 16 * (M + 1) :=
    ⟨16 * (M + 1) / ε, by positivity, by field_simp⟩
  have hC := l2UpdateC_pos
  have hexpT : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hexpT0 : 0 < Real.exp (-T) := Real.exp_pos _
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = Real.exp (-T) / (64 * (l2UpdateC + 1)) := ⟨_, rfl⟩
  have hμ₀ : 0 < μ := by rw [hμdef]; positivity
  have hμ64 : μ * (64 * (l2UpdateC + 1)) = Real.exp (-T) := by rw [hμdef]; field_simp
  have hμ₁ : μ ≤ 1 / 64 := by nlinarith
  have hCμ : l2UpdateC * μ ≤ Real.exp (-T) := by nlinarith
  have h6μ : 6 * μ ≤ Real.exp (-T) := by nlinarith
  have hp1 : p < 1 := by linarith
  have hq : 0 < 1 - p := by linarith
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, X₀ = l2Updatec * p * (1 - p) * μ ^ 6 * R ^ 2 := ⟨_, rfl⟩
  have hX₀pos : 0 < X₀ := by
    have := l2Updatec_pos
    rw [hX₀]
    positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 8 * L₀ / (ε * X₀) := ⟨_, rfl⟩
  refine ⟨⌈4 / ε⌉₊ + ⌈Q ^ 2⌉₊ + 1, μ ^ 4, by positivity, ?_, ?_⟩
  · calc μ ^ 4 ≤ (1 / 64) ^ 4 := pow_le_pow_left₀ hμ₀.le hμ₁ 4
      _ < 1 := by norm_num
  intro L n N g B hL hLL₀ hn hN hN2 hg hgη hwin hgL hB
  -- facts about `n`
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hεn : 4 ≤ ε * n := by
    have h1 : (⌈4 / ε⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈4 / ε⌉₊ ≤ n)
    have h2 := Nat.le_ceil (4 / ε)
    rw [div_le_iff₀ hε₀] at h2
    have h3 := mul_le_mul_of_nonneg_right h1 hε₀.le
    linarith
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hgap8 : 8 * L₀ < ε * X₀ * Real.sqrt n := by
    have hnQ : Q ^ 2 < n := by
      have h1 : (⌈Q ^ 2⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : ⌈Q ^ 2⌉₊ + 1 ≤ n)
      linarith [Nat.le_ceil (Q ^ 2)]
    have hQ0 : 0 ≤ Q := by rw [hQ]; exact div_nonneg (by linarith) (by positivity)
    have hQsq : Q < Real.sqrt n := by
      rw [show Q = Real.sqrt (Q ^ 2) by rw [Real.sqrt_sq hQ0]]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hnQ
    rw [hQ, div_lt_iff₀ (by positivity)] at hQsq
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNs : 0 < N * Real.sqrt n := by positivity
  have hLpos : 0 < L := by linarith
  -- the parameters of the two halves
  have hKn : (⌊ε * n⌋₊ : ℝ) ≤ ε * n := Nat.floor_le (by positivity)
  have hKn' : ⌊ε * n⌋₊ ≤ n := by
    have : ε * n ≤ n := mul_le_of_le_one_left (by positivity) hε₁.le
    exact_mod_cast hKn.trans this
  have hK1 : ε * n < ⌊ε * n⌋₊ + 1 := Nat.lt_floor_add_one _
  have h2m : 2 * (⌊ε * n⌋₊ / 2) ≤ ⌊ε * n⌋₊ := by omega
  have hmK : ⌊ε * n⌋₊ / 2 ≤ ⌊ε * n⌋₊ := by omega
  have hm4 : ε * n / 4 ≤ (⌊ε * n⌋₊ / 2 : ℕ) := by
    have h1 : ⌊ε * n⌋₊ ≤ 2 * (⌊ε * n⌋₊ / 2) + 1 := by omega
    have h2 : (⌊ε * n⌋₊ : ℝ) ≤ 2 * (⌊ε * n⌋₊ / 2 : ℕ) + 1 := by exact_mod_cast h1
    linarith
  have hr1 : ((⌊ε * n⌋₊ / 2 : ℕ) : ℝ) / 2 ≤ ((⌊ε * n⌋₊ / 2 + 1) / 2 : ℕ) := by
    have h1 : ⌊ε * n⌋₊ / 2 ≤ 2 * ((⌊ε * n⌋₊ / 2 + 1) / 2) := by omega
    have h2 : ((⌊ε * n⌋₊ / 2 : ℕ) : ℝ) ≤ 2 * ((⌊ε * n⌋₊ / 2 + 1) / 2 : ℕ) := by
      exact_mod_cast h1
    linarith
  have hr2 : ε * n / 8 ≤ ((⌊ε * n⌋₊ / 2 : ℕ) : ℝ) + 1 - ((⌊ε * n⌋₊ / 2 + 1) / 2 : ℕ) := by
    have h1 : 2 * ((⌊ε * n⌋₊ / 2 + 1) / 2) ≤ ⌊ε * n⌋₊ / 2 + 1 := by omega
    have h2 : 2 * (((⌊ε * n⌋₊ / 2 + 1) / 2 : ℕ) : ℝ) ≤ (⌊ε * n⌋₊ / 2 : ℕ) + 1 := by
      exact_mod_cast h1
    linarith
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = L / (2 * (N * Real.sqrt n)) := ⟨_, rfl⟩
  have hHpos : 0 < H := by rw [hH]; positivity
  have h2H : 2 * H = L / (N * Real.sqrt n) := by rw [hH]; field_simp
  have hcsH : (p / Real.sqrt 2 + 1 - p) * L / (N * Real.sqrt n) =
      (p * Real.sqrt 2 + 2 * (1 - p)) * H := by
    rw [div_sqrt_two_eq, mul_div_assoc, ← h2H]
    ring
  obtain ⟨hcspos, hc₁, hc₂⟩ := threshold_bounds hp₀ hp₁ hHpos
  rw [← hcsH] at hcspos hc₁ hc₂
  have hgH : ∀ t, g t ≤ 2 * H := fun t => h2H ▸ hgL t
  have hH8 : 8 * (R / (N * Real.sqrt n)) ≤ H := by
    rw [hH, mul_div_assoc', div_le_div_iff₀ hNs (by positivity)]
    have := mul_le_mul_of_nonneg_right hL hNs.le
    nlinarith
  have hwin' : ∀ a : ℤ, ∑ t ∈ Ico a (a + N), g t ≤ R / (N * Real.sqrt n) * N := by
    intro a
    rw [show R / (N * Real.sqrt n) * N = R / Real.sqrt n by field_simp]
    exact hwin a
  have hgap := tsum_sq_lt_drops hg hNpos hn1 (by linarith) hε₀ hgL hLL₀ hX₀pos
    (R := R) (Z := l2Updatec * p * (1 - p) * μ ^ 6) (by rw [hX₀]) hgap8 hr2
  -- the two halves
  have hpart1 := card_forall_not_spikeFree_le B hB hp₀ hp1 hμ₀ hμ₁ (by positivity) hN hH8 hg hgη
    hwin' hmK hgap
  have hpart2 := card_spikeFree_and_large_le B hB hp₀ hp1 hμ₀.le hN hHpos hg hgH hcspos hc₁ hc₂
    h2m
  have hsplit : (#{X ∈ Fintype.piFinset B | ∃ t, (p / Real.sqrt 2 + 1 - p) * L /
        (N * Real.sqrt n) < averaged p g (extZ X) ⌊ε * n⌋₊ t} : ℝ) ≤
      #{X ∈ Fintype.piFinset B | ∀ i ≤ ⌊ε * n⌋₊ / 2,
        ¬ SpikeFree N μ H (averaged p g (extZ X) i)} +
      #{X ∈ Fintype.piFinset B | (∃ i ≤ ⌊ε * n⌋₊ / 2, SpikeFree N μ H (averaged p g (extZ X) i)) ∧
        ∃ t, (p / Real.sqrt 2 + 1 - p) * L / (N * Real.sqrt n) <
          averaged p g (extZ X) ⌊ε * n⌋₊ t} := by
    rw [← Nat.cast_add]
    refine Nat.cast_le.2 ((card_le_card ?_).trans (card_union_le _ _))
    intro X hX
    rw [mem_filter] at hX
    rw [mem_union, mem_filter, mem_filter]
    by_cases hE : ∃ i ≤ ⌊ε * n⌋₊ / 2, SpikeFree N μ H (averaged p g (extZ X) i)
    · exact Or.inr ⟨hX.1, hE, hX.2⟩
    · push Not at hE
      exact Or.inl ⟨hX.1, hE⟩
  have hfl := floor_inv_threshold_le hp₀ hp₁ (L := L) (by linarith) hNpos hN2 hn1
  have hfinal := refinement_final_bound (by linarith : (0 : ℝ) ≤ M) hT hT0
    (mul_nonneg hC.le hμ₀.le) hμ₀.le hCμ h6μ hm4 hr1 (by omega) hKn' hfl
  have hA0 : (0 : ℝ) ≤ #(Fintype.piFinset B) := Nat.cast_nonneg _
  calc _ ≤ _ := hsplit
    _ ≤ _ := add_le_add hpart1 hpart2
    _ = _ := (add_mul _ _ _).symm.trans (by ring)
    _ ≤ Real.exp (-(M * n)) * #(Fintype.piFinset B) := mul_le_mul_of_nonneg_right hfinal hA0

end MathlibExt.Probability.RandomBernoulliMatrices
