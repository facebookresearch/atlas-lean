/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.TrackerMeans
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Partial derivatives of the tracker polynomials of a nibble round

For an `r`-uniform linear hypergraph `H` with all degrees at most `D` and edge probability `p`
with $p D \le 1$, every expected partial derivative, with respect to a nonempty set of coins,
of the five tracker polynomials of `PseudorandomMatching.TrackerLinks` is bounded:

* `covLin_effect_le`: by `r`;
* `covQuad_effect_le`: by `2 r^2`;
* `survLin_effect_le`: by `r (r D)`;
* `degLin_effect_le`: by `r`;
* `degQuad_effect_le`: by `r^2`.

These are the inputs of the Kim–Vu inequality in the nibble behind Corollary 4.3 of
D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), 537–618.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Finset
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

/-! ### Generic sums -/

theorem sum_filter_eq_le {κ γ : Type*} [DecidableEq γ] (J : Finset κ) (a : κ → γ)
    (w : κ → ℝ) (hinj : ∀ j ∈ J, ∀ j' ∈ J, a j = a j' → j = j') {b : ℝ} (hb : 0 ≤ b)
    (hw : ∀ j ∈ J, w j ≤ b) (x : γ) : ∑ j ∈ J with a j = x, w j ≤ b := by
  have hcard : (J.filter fun j => a j = x).card ≤ 1 :=
    card_le_one.2 fun j hj j' hj' => hinj j (mem_filter.1 hj).1 j' (mem_filter.1 hj').1
      ((mem_filter.1 hj).2.trans (mem_filter.1 hj').2.symm)
  have h1 := sum_le_card_nsmul (J.filter fun j => a j = x) w b
    fun j hj => hw j (mem_filter.1 hj).1
  rw [nsmul_eq_mul] at h1
  have h2 : ((J.filter fun j => a j = x).card : ℝ) ≤ 1 := by exact_mod_cast hcard
  nlinarith

theorem sum_sigma_filter_fst {κ γ : Type*} (J : Finset κ) (t : κ → Finset γ) (P : κ → Prop)
    [DecidablePred P] (f : (Σ _ : κ, γ) → ℝ) :
    ∑ j ∈ J.sigma t with P j.1, f j = ∑ e ∈ J with P e, ∑ c ∈ t e, f ⟨e, c⟩ := by
  rw [sum_filter, sum_sigma, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> first | rfl | simp

theorem sum_sigma_filter_snd {κ γ : Type*} [DecidableEq γ] (J : Finset κ) (t : κ → Finset γ)
    (x : γ) (f : (Σ _ : κ, γ) → ℝ) :
    ∑ j ∈ J.sigma t with j.2 = x, f j = ∑ e ∈ J with x ∈ t e, f ⟨e, x⟩ := by
  rw [sum_filter, sum_sigma, sum_filter]
  exact sum_congr rfl fun e _ => sum_ite_eq' (t e) x (fun c => f ⟨e, c⟩)

theorem sum_sigma_filter_snd_pred {κ γ : Type*} (J : Finset κ) (t : κ → Finset γ)
    (Q : γ → Prop) [DecidablePred Q] (f : (Σ _ : κ, γ) → ℝ) :
    ∑ j ∈ J.sigma t with Q j.2, f j = ∑ e ∈ J, ∑ c ∈ t e with Q c, f ⟨e, c⟩ := by
  rw [sum_filter, sum_sigma]
  exact sum_congr rfl fun e _ => (sum_filter _ _).symm

theorem sum_ite_const_eq {κ : Type*} (J : Finset κ) (P : κ → Prop) [DecidablePred P] (c : ℝ) :
    ∑ e ∈ J, (if P e then c else 0) = c * (J.filter P).card := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem sum_offDiag_filter_fst_le {γ : Type*} [DecidableEq γ] (A : Finset γ) (g : γ → ℝ)
    (hg : ∀ c, 0 ≤ g c) (x : γ) :
    ∑ y ∈ A.offDiag with y.1 = x, g y.2 ≤ if x ∈ A then ∑ c ∈ A, g c else 0 := by
  split_ifs with hx
  · have hinj : Set.InjOn Prod.snd ((A.offDiag.filter fun y => y.1 = x) : Set (γ × γ)) := by
      intro y hy y' hy' h
      have h1 := (mem_filter.1 hy).2
      have h2 := (mem_filter.1 hy').2
      exact Prod.ext (h1.trans h2.symm) h
    rw [← sum_image hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ => hg c
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
    exact (mem_offDiag.1 (mem_filter.1 hy).1).2.1
  · refine le_of_eq (sum_eq_zero fun y hy => ?_)
    have h1 := (mem_offDiag.1 (mem_filter.1 hy).1).1
    rw [(mem_filter.1 hy).2] at h1
    exact absurd h1 hx

theorem sum_offDiag_filter_snd_le {γ : Type*} [DecidableEq γ] (A : Finset γ) (g : γ → ℝ)
    (hg : ∀ c, 0 ≤ g c) (x : γ) :
    ∑ y ∈ A.offDiag with y.2 = x, g y.1 ≤ if x ∈ A then ∑ c ∈ A, g c else 0 := by
  split_ifs with hx
  · have hinj : Set.InjOn Prod.fst ((A.offDiag.filter fun y => y.2 = x) : Set (γ × γ)) := by
      intro y hy y' hy' h
      have h1 := (mem_filter.1 hy).2
      have h2 := (mem_filter.1 hy').2
      exact Prod.ext h (h1.trans h2.symm)
    rw [← sum_image hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ => hg c
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
    exact (mem_offDiag.1 (mem_filter.1 hy).1).1
  · refine le_of_eq (sum_eq_zero fun y hy => ?_)
    have h1 := (mem_offDiag.1 (mem_filter.1 hy).1).2.1
    rw [(mem_filter.1 hy).2] at h1
    exact absurd h1 hx

theorem sum_offDiag_filter_pair_le {γ : Type*} [DecidableEq γ] (A : Finset γ) (x y : γ) :
    ∑ c ∈ A.offDiag with c.1 = x ∧ c.2 = y, (1 / 2 : ℝ) ≤ if x ∈ A then 1 / 2 else 0 := by
  split_ifs with hx
  · have := sum_filter_eq_le A.offDiag id (fun _ => (1 / 2 : ℝ)) (fun j _ j' _ h => h)
      (by norm_num) (fun _ _ => le_rfl) (x, y)
    simpa [Prod.ext_iff] using this
  · refine le_of_eq (sum_eq_zero fun c hc => ?_)
    have h1 := (mem_offDiag.1 (mem_filter.1 hc).1).1
    rw [(mem_filter.1 hc).2.1] at h1
    exact absurd h1 hx

/-! ### Counting coins in linear hypergraphs -/

variable {V : Type} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ} {p D : ℝ}

theorem card_filter_inter_nonempty_le (f : Finset V) :
    ((H.filter fun e => (f ∩ e).Nonempty).card : ℝ) ≤ ∑ u ∈ f, (degree H u : ℝ) := by
  have hsub : (H.filter fun e => (f ∩ e).Nonempty) ⊆
      f.biUnion fun u => H.filter fun e => u ∈ e := by
    intro e he
    obtain ⟨heH, u, hu⟩ := mem_filter.1 he
    rw [mem_inter] at hu
    exact mem_biUnion.2 ⟨u, hu.1, mem_filter.2 ⟨heH, hu.2⟩⟩
  have h : (H.filter fun e => (f ∩ e).Nonempty).card ≤ ∑ u ∈ f, degree H u :=
    (card_le_card hsub).trans card_biUnion_le
  exact_mod_cast h

theorem otherCoins_subset_hitCoinsOf (e : Finset V) : otherCoins H e ⊆ hitCoinsOf H e := by
  intro c hc
  cases c with
  | inl f =>
    rw [otherCoins_eq_meetCoins, mem_meetCoins_inl] at hc
    exact mem_hitCoinsOf_inl.2 hc.2
  | inr u =>
    rw [otherCoins_eq_meetCoins, mem_meetCoins_inr] at hc
    exact mem_hitCoinsOf_inr.2 hc

theorem card_attach_filter_hitCoinsOf_le (hr : ∀ e ∈ H, e.card = r) (hr1 : 1 ≤ r)
    (hD : ∀ v, (degree H v : ℝ) ≤ D) (x : Coin H) :
    ((H.attach.filter fun e => x ∈ hitCoinsOf H e.1).card : ℝ) ≤ r * D := by
  cases x with
  | inl f =>
    rw [filter_congr fun e _ => mem_hitCoinsOf_inl (e := e.1) (f := f),
      card_attach_filter (fun e => (f.1 ∩ e).Nonempty)]
    refine (card_filter_inter_nonempty_le f.1).trans ?_
    calc ∑ u ∈ f.1, (degree H u : ℝ) ≤ ∑ _u ∈ f.1, D := sum_le_sum fun u _ => hD u
      _ = r * D := by rw [sum_const, hr f.1 f.2, nsmul_eq_mul]
  | inr u =>
    rw [filter_congr fun e _ => mem_hitCoinsOf_inr (e := e.1) (u := u),
      card_attach_filter (fun e => u ∈ e)]
    have h0 : (0 : ℝ) ≤ degree H u := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have h2 : ((H.filter fun e => u ∈ e).card : ℝ) = degree H u := rfl
    nlinarith [hD u]

theorem card_degJ_filter_meet_le (hH : IsLinear H) (hr : ∀ e ∈ H, e.card = r) (hr1 : 1 ≤ r)
    (v : V) (x : Coin H) :
    (((degJ H v).filter fun e => x ∈ meetCoins H e.1 (e.1.erase v)).card : ℝ) ≤ r := by
  rw [degJ, filter_filter]
  cases x with
  | inl f =>
    rw [filter_congr fun e _ => and_congr_right' (mem_meetCoins_inl (e := e.1) (s := e.1.erase v)
      (f := f)), card_attach_filter (fun e => v ∈ e ∧ f.1 ≠ e ∧ (f.1 ∩ e.erase v).Nonempty)]
    have h := card_filter_meet_erase_le hH f.1 v
    rw [hr f.1 f.2] at h
    exact_mod_cast h
  | inr u =>
    rw [filter_congr fun e _ => and_congr_right' (mem_meetCoins_inr (e := e.1) (s := e.1.erase v)
      (u := u)), card_attach_filter (fun e => v ∈ e ∧ u ∈ e.erase v)]
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hle : (H.filter fun e => v ∈ e ∧ u ∈ e.erase v).card ≤ 1 := by
      by_cases huv : u = v
      · subst huv
        rw [card_le_one]
        intro e he
        simp at he
      · refine (card_le_card fun e he => ?_).trans (card_filter_mem_mem_le_one hH huv)
        rw [mem_filter] at he ⊢
        exact ⟨he.1, he.2.1, mem_of_mem_erase he.2.2⟩
    have : ((H.filter fun e => v ∈ e ∧ u ∈ e.erase v).card : ℝ) ≤ 1 := by exact_mod_cast hle
    linarith

/-! ### The bounds -/

theorem card_inter_le_of_mem (hr : ∀ e ∈ H, e.card = r) (S : Finset V) (e : {e // e ∈ H}) :
    ((S ∩ e.1).card : ℝ) ≤ r := by
  rw [← hr e.1 e.2]
  exact_mod_cast card_le_card inter_subset_right

/-- **Partial derivatives of `covLin`.** At most `r`. -/
theorem covLin_effect_le (hr : ∀ e ∈ H, e.card = r) (S : Finset V) {A : Finset (Coin H)}
    (hA : A.Nonempty) :
    ieffect (coinProb H p D) (covJ H S) (fun e => {Sum.inl e}) (fun e => ((S ∩ e.1).card : ℝ))
      A ≤ r :=
  ieffect_singleton_le _ _ (fun e => Sum.inl e) _ (fun _ _ => Nat.cast_nonneg _)
    (fun x => sum_filter_eq_le _ _ _ (fun _ _ _ _ h => Sum.inl_injective h) (Nat.cast_nonneg r)
      (fun e _ => card_inter_le_of_mem hr S e) x) hA

/-- **Partial derivatives of `survLin`.** At most `r (r D)`. -/
theorem survLin_effect_le (hr : ∀ e ∈ H, e.card = r) (hr1 : 1 ≤ r)
    (hD : ∀ v, (degree H v : ℝ) ≤ D) (S : Finset V) {A : Finset (Coin H)}
    (hA : A.Nonempty) :
    ieffect (coinProb H p D) ((covJ H S).sigma fun e => hitCoinsOf H e.1) (fun j => {j.2})
      (fun j => ((S ∩ j.1.1).card : ℝ)) A ≤ r * (r * D) := by
  refine ieffect_singleton_le (coinProb H p D) ((covJ H S).sigma fun e => hitCoinsOf H e.1)
    (fun j : (Σ _ : {e // e ∈ H}, Coin H) => j.2) (fun j => ((S ∩ j.1.1).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (fun x => ?_) hA
  rw [sum_sigma_filter_snd]
  calc ∑ e ∈ covJ H S with x ∈ hitCoinsOf H e.1, ((S ∩ e.1).card : ℝ)
      ≤ ∑ e ∈ covJ H S with x ∈ hitCoinsOf H e.1, (r : ℝ) :=
        sum_le_sum fun e _ => card_inter_le_of_mem hr S e
    _ = r * ((covJ H S).filter fun e => x ∈ hitCoinsOf H e.1).card := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ r * (r * D) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
        refine le_trans ?_ (card_attach_filter_hitCoinsOf_le hr hr1 hD x)
        refine Nat.cast_le.2 (card_le_card fun e he => ?_)
        rw [mem_filter] at he ⊢
        exact ⟨mem_attach _ _, he.2⟩

/-- **Partial derivatives of `degLin`.** At most `r`. -/
theorem degLin_effect_le (hH : IsLinear H) (hr : ∀ e ∈ H, e.card = r) (hr1 : 1 ≤ r) (v : V)
    {A : Finset (Coin H)} (hA : A.Nonempty) :
    ieffect (coinProb H p D) ((degJ H v).sigma fun e => meetCoins H e.1 (e.1.erase v))
      (fun j => {j.2}) (fun _ => 1) A ≤ r := by
  refine ieffect_singleton_le (coinProb H p D)
    ((degJ H v).sigma fun e => meetCoins H e.1 (e.1.erase v))
    (fun j : (Σ _ : {e // e ∈ H}, Coin H) => j.2) (fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) (fun x => ?_) hA
  rw [sum_sigma_filter_snd, sum_const, nsmul_eq_mul, mul_one]
  exact card_degJ_filter_meet_le hH hr hr1 v x

/-- **Partial derivatives of `covQuad`.** At most `2 r^2` when $p D \le 1$. -/
theorem covQuad_effect_le (hH : IsLinear H) (hr : ∀ e ∈ H, e.card = r) (hr1 : 1 ≤ r)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hpD : p * D ≤ 1) (hD : ∀ v, (degree H v : ℝ) ≤ D)
    (hD0 : 0 ≤ D) (S : Finset V) {A : Finset (Coin H)} (hA : A.Nonempty) :
    ieffect (coinProb H p D) ((covJ H S).sigma fun e => otherCoins H e.1)
      (fun j => {Sum.inl j.1, j.2}) (fun j => ((S ∩ j.1.1).card : ℝ)) A ≤ 2 * r ^ 2 := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1.le⟩
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hpD0 : 0 ≤ p * D := mul_nonneg hp0 hD0
  refine ieffect_pair_le (coinProb H p D) ((covJ H S).sigma fun e => otherCoins H e.1)
    (fun j : (Σ _ : {e // e ∈ H}, Coin H) => (Sum.inl j.1 : Coin H)) (fun j => j.2)
    (fun j => ((S ∩ j.1.1).card : ℝ)) (B := 2 * (r : ℝ) ^ 2)
    (fun _ _ => Nat.cast_nonneg _) (fun j hj => ?_) (by positivity) (fun x => ?_)
    (fun x y => ?_) hA
  · intro h
    have hc := (mem_sigma.1 hj).2
    have hmem : (Sum.inl j.1 : Coin H) ∈ otherCoins H j.1.1 := by
      rw [h]
      exact hc
    exact inl_notMem_otherCoins j.1.2 hmem
  · rw [sum_sigma_filter_fst (covJ H S) (fun e => otherCoins H e.1) (fun e => Sum.inl e = x),
      sum_sigma_filter_snd]
    have hfirst : ∑ e ∈ covJ H S with Sum.inl e = x, ∑ c ∈ otherCoins H e.1,
        ((S ∩ e.1).card : ℝ) * (coinProb H p D c : ℝ) ≤ r * (r * (p * D)) := by
      refine sum_filter_eq_le _ (fun e => Sum.inl e) _ (fun _ _ _ _ h => Sum.inl_injective h)
        (by positivity) (fun e _ => ?_) x
      rw [← mul_sum]
      have hmass : ∑ c ∈ otherCoins H e.1, (coinProb H p D c : ℝ) ≤ r * (p * D) := by
        rw [otherCoins_eq_meetCoins]
        have := sum_meetCoins_prob_le hH e.2 (subset_refl _) hp0 hp1 hD
        rwa [hr e.1 e.2] at this
      exact mul_le_mul (card_inter_le_of_mem hr S e) hmass
        (sum_nonneg fun c _ => coinProb_nonneg c) (Nat.cast_nonneg r)
    have hsecond : ∑ e ∈ covJ H S with x ∈ otherCoins H e.1,
        ((S ∩ e.1).card : ℝ) * (coinProb H p D (Sum.inl e) : ℝ) ≤ (r * D) * (r * p) := by
      calc ∑ e ∈ covJ H S with x ∈ otherCoins H e.1,
            ((S ∩ e.1).card : ℝ) * (coinProb H p D (Sum.inl e) : ℝ)
          ≤ ∑ e ∈ covJ H S with x ∈ otherCoins H e.1, (r : ℝ) * p :=
            sum_le_sum fun e _ => by
              rw [coinProb_inl hp]
              exact mul_le_mul_of_nonneg_right (card_inter_le_of_mem hr S e) hp0
        _ = ((covJ H S).filter fun e => x ∈ otherCoins H e.1).card * (r * p) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (r * D) * (r * p) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine le_trans ?_ (card_attach_filter_hitCoinsOf_le hr hr1 hD x)
            refine Nat.cast_le.2 (card_le_card fun e he => ?_)
            rw [mem_filter] at he ⊢
            exact ⟨mem_attach _ _, otherCoins_subset_hitCoinsOf e.1 he.2⟩
    nlinarith
  · have hinj : ∀ j ∈ (covJ H S).sigma (fun e => otherCoins H e.1),
        ∀ j' ∈ (covJ H S).sigma (fun e => otherCoins H e.1),
        ((Sum.inl j.1, j.2) : Coin H × Coin H) = (Sum.inl j'.1, j'.2) → j = j' := by
      rintro ⟨e, c⟩ - ⟨e', c'⟩ - h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    have hw : ∀ j ∈ (covJ H S).sigma (fun e => otherCoins H e.1), ((S ∩ j.1.1).card : ℝ) ≤ r :=
      fun j _ => card_inter_le_of_mem hr S j.1
    have h1 := sum_filter_eq_le _ _ _ hinj (Nat.cast_nonneg r) hw (x, y)
    have h2 := sum_filter_eq_le _ _ _ hinj (Nat.cast_nonneg r) hw (y, x)
    simp only [Prod.mk.injEq] at h1 h2
    nlinarith

/-- **Partial derivatives of `degQuad`.** At most `r^2` when $p D \le 1$. -/
theorem degQuad_effect_le (hH : IsLinear H) (hr : ∀ e ∈ H, e.card = r) (hr1 : 1 ≤ r)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hpD : p * D ≤ 1) (hD : ∀ v, (degree H v : ℝ) ≤ D)
    (hD0 : 0 ≤ D) (v : V) {A : Finset (Coin H)} (hA : A.Nonempty) :
    ieffect (coinProb H p D) ((degJ H v).sigma fun e => (meetCoins H e.1 (e.1.erase v)).offDiag)
      (fun j => {j.2.1, j.2.2}) (fun _ => 1 / 2) A ≤ r ^ 2 := by
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hpD0 : 0 ≤ p * D := mul_nonneg hp0 hD0
  have hmass : ∀ e ∈ degJ H v,
      ∑ c ∈ meetCoins H e.1 (e.1.erase v), (coinProb H p D c : ℝ) ≤ r * (p * D) := by
    intro e he
    have := sum_meetCoins_prob_le hH e.2 (erase_subset v e.1) hp0 hp1 hD
    rw [card_erase_of_degJ hr he] at this
    nlinarith
  have hcnt := card_degJ_filter_meet_le hH hr hr1 v
  refine ieffect_pair_le (coinProb H p D)
    ((degJ H v).sigma fun e => (meetCoins H e.1 (e.1.erase v)).offDiag)
    (fun j : (Σ _ : {e // e ∈ H}, Coin H × Coin H) => j.2.1) (fun j => j.2.2)
    (fun _ => (1 / 2 : ℝ)) (B := (r : ℝ) ^ 2) (fun _ _ => by norm_num)
    (fun j hj => (mem_offDiag.1 (mem_sigma.1 hj).2).2.2) (by positivity) (fun x => ?_)
    (fun x y => ?_) hA
  · rw [sum_sigma_filter_snd_pred (degJ H v) (fun e => (meetCoins H e.1 (e.1.erase v)).offDiag)
        (fun c => c.1 = x),
      sum_sigma_filter_snd_pred (degJ H v) (fun e => (meetCoins H e.1 (e.1.erase v)).offDiag)
        (fun c => c.2 = x)]
    have hbound : ∀ e ∈ degJ H v,
        (if x ∈ meetCoins H e.1 (e.1.erase v) then
          ∑ c ∈ meetCoins H e.1 (e.1.erase v), (1 / 2 : ℝ) * (coinProb H p D c : ℝ) else 0) ≤
        if x ∈ meetCoins H e.1 (e.1.erase v) then (1 / 2 : ℝ) * (r * (p * D)) else 0 := by
      intro e he
      split_ifs
      · rw [← mul_sum]
        linarith [hmass e he]
      · exact le_rfl
    have hA1 : ∑ e ∈ degJ H v, ∑ c ∈ (meetCoins H e.1 (e.1.erase v)).offDiag with c.1 = x,
        (1 / 2 : ℝ) * (coinProb H p D c.2 : ℝ) ≤
        (1 / 2 : ℝ) * (r * (p * D)) *
          ((degJ H v).filter fun e => x ∈ meetCoins H e.1 (e.1.erase v)).card := by
      rw [← sum_ite_const_eq]
      refine sum_le_sum fun e he => le_trans ?_ (hbound e he)
      exact sum_offDiag_filter_fst_le _ (fun c => (1 / 2 : ℝ) * (coinProb H p D c : ℝ))
        (fun c => mul_nonneg (by norm_num) (coinProb_nonneg c)) x
    have hA2 : ∑ e ∈ degJ H v, ∑ c ∈ (meetCoins H e.1 (e.1.erase v)).offDiag with c.2 = x,
        (1 / 2 : ℝ) * (coinProb H p D c.1 : ℝ) ≤
        (1 / 2 : ℝ) * (r * (p * D)) *
          ((degJ H v).filter fun e => x ∈ meetCoins H e.1 (e.1.erase v)).card := by
      rw [← sum_ite_const_eq]
      refine sum_le_sum fun e he => le_trans ?_ (hbound e he)
      exact sum_offDiag_filter_snd_le _ (fun c => (1 / 2 : ℝ) * (coinProb H p D c : ℝ))
        (fun c => mul_nonneg (by norm_num) (coinProb_nonneg c)) x
    have hc := hcnt x
    have hc0 : (0 : ℝ) ≤ ((degJ H v).filter fun e => x ∈ meetCoins H e.1 (e.1.erase v)).card :=
      Nat.cast_nonneg _
    have hk : 0 ≤ (1 / 2 : ℝ) * (r * (p * D)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hc hk]
  · rw [sum_sigma_filter_snd_pred (degJ H v) (fun e => (meetCoins H e.1 (e.1.erase v)).offDiag)
        (fun c => c.1 = x ∧ c.2 = y),
      sum_sigma_filter_snd_pred (degJ H v) (fun e => (meetCoins H e.1 (e.1.erase v)).offDiag)
        (fun c => c.1 = y ∧ c.2 = x)]
    have hB : ∀ a b : Coin H, ∑ e ∈ degJ H v,
        ∑ c ∈ (meetCoins H e.1 (e.1.erase v)).offDiag with c.1 = a ∧ c.2 = b, (1 / 2 : ℝ) ≤
        (1 / 2 : ℝ) * ((degJ H v).filter fun e => a ∈ meetCoins H e.1 (e.1.erase v)).card := by
      intro a b
      rw [← sum_ite_const_eq]
      exact sum_le_sum fun e _ => sum_offDiag_filter_pair_le _ a b
    have h1 := hB x y
    have h2 := hB y x
    have hcx := hcnt x
    have hcy := hcnt y
    nlinarith

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
