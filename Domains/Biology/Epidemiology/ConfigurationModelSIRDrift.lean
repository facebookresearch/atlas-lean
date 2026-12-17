/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIRStopped

/-!
# One-step means of the annealed SIR chain

Under the invariant that every half-edge of a susceptible vertex is free, the mean of a
function of the next state of the annealed chain splits into firings and recoveries
(`expect_annKernel`). For each degree `k`, the number of susceptible vertices of degree `k`
divided by the deterministic survival product `∏_{i < j} (1 - k / (X₀ - 2 i - 1))`, `j` the
number of firings so far, keeps its mean in one step (`expect_annKernel_suscRatio`).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset MathlibExt.Combinatorics.PerfectMatching MathlibExt.Probability.AbsorptionLaw
open MathlibExt.Probability.Process.EventJumpHold MathlibExt.Probability.KernelMartingale
open ProbabilityTheory
open scoped ENNReal

variable {n : ℕ} {d : Fin n → ℕ} {β ρ : ℝ}

/-! ### Counting half-edges -/

-- The half-edges at the vertices satisfying `P` number `∑_{P i} d i`.
theorem card_filter_halfEdge (P : Fin n → Prop) [DecidablePred P] :
    (univ.filter fun h : HalfEdge d => P h.1).card = ∑ i ∈ univ.filter P, d i := by
  rw [show (univ.filter fun h : HalfEdge d => P h.1) =
      (univ.filter P).sigma fun _ => univ by ext h; simp]
  rw [card_sigma]
  simp

/-- **Susceptible vertices of a given degree.** For `k ∈ ℕ` and an annealed state `(x, F)`, the
number of vertices `i` with `x i = 0` and degree `d i = k`.

Source: introduced here, for the proof of the small-outbreak theorem. -/
def susc (k : ℕ) (s : AnnState d) : ℕ := (univ.filter fun i => s.1 i = 0 ∧ d i = k).card

/-- **The invariant of the annealed chain.** An annealed state `(x, F)` satisfies it when every
half-edge at a susceptible vertex is in `F` and the number `X₀ - |F|` of half-edges that are no
longer free is even, where `X₀` is the number of all half-edges.

Source: introduced here, for the proof of the small-outbreak theorem. -/
def AnnInv (s : AnnState d) : Prop :=
  (∀ h : HalfEdge d, s.1 h.1 = 0 → h ∈ s.2) ∧ Even (Fintype.card (HalfEdge d) - s.2.card)

theorem annInv_start (x₀ : Fin n → Fin 3) : AnnInv (d := d) (x₀, univ) :=
  ⟨fun h _ => mem_univ h, by simp⟩

private theorem annInv_annSucc {s : AnnState d} (hs : AnnInv s) {e : AnnEvent d}
    (he : annRate β ρ e s ≠ 0) : AnnInv (annSucc e s) := by
  obtain ⟨hsus, hev⟩ := hs
  rcases e with ⟨h, h'⟩ | j
  · have hp : h ∈ s.2 ∧ s.1 h.1 = 1 ∧ h' ∈ s.2.erase h := by
      simp only [annRate] at he
      split_ifs at he with hc
      · exact hc
      · exact absurd rfl he
    have hne : h' ≠ h := ne_of_mem_erase hp.2.2
    have hh'F : h' ∈ s.2 := mem_of_mem_erase hp.2.2
    refine ⟨fun g hg => ?_, ?_⟩
    · simp only [annSucc] at hg ⊢
      obtain ⟨hg0, hgi⟩ := infectAt_eq_zero hg
      have hgh : g ≠ h := fun e => by rw [e, hp.2.1] at hg0; exact absurd hg0 (by decide)
      have hgh' : g ≠ h' := by
        intro e
        have hv : g.1 = h'.1 := by rw [e]
        exact hgi (hv ▸ hg0) hv
      simp [erase₂, hgh, hgh', hsus g hg0]
    · simp only [annSucc, erase₂]
      have h1 : (s.2.erase h).card = s.2.card - 1 := card_erase_of_mem hp.1
      have h2 : ((s.2.erase h).erase h').card = (s.2.erase h).card - 1 :=
        card_erase_of_mem hp.2.2
      have hle : s.2.card ≤ Fintype.card (HalfEdge d) := card_le_univ _
      have h2le : 2 ≤ s.2.card := by
        have := card_pos.mpr ⟨h', hp.2.2⟩; rw [h1] at this; omega
      rw [h2, h1, show Fintype.card (HalfEdge d) - (s.2.card - 1 - 1) =
        Fintype.card (HalfEdge d) - s.2.card + 2 by omega]
      exact hev.add (by decide)
  · refine ⟨fun g hg => ?_, hev⟩
    simp only [annSucc] at hg ⊢
    by_cases hgj : g.1 = j
    · rw [hgj, Function.update_self] at hg; exact absurd hg (by decide)
    · rw [Function.update_of_ne hgj] at hg; exact hsus g hg

/-! ### The one-step mean -/

theorem expect_annKernel {hβ : 0 ≤ β} {hρ : 0 ≤ ρ} {s : AnnState d}
    (hW : totalRate (annRate β ρ) s ≠ 0) (g : AnnState d → ℝ) :
    PMF.expect (annKernel hβ hρ s) g =
      (∑ e, annRate β ρ e s * g (annSucc e s)) / totalRate (annRate β ρ) s := by
  classical
  have hWpos : 0 < totalRate (annRate β ρ) s :=
    lt_of_le_of_ne (sum_nonneg fun e _ => annRate_nonneg hβ hρ e s) (Ne.symm hW)
  let : MeasurableSpace (AnnEvent d) := ⊤
  have : MeasurableSingletonClass (AnnEvent d) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  rw [annKernel, jumpPMF, dite_eq_right hW, PMF.expect_map, PMF.expect_eq_sum, sum_div]
  refine sum_congr rfl fun e _ => ?_
  rw [eventPMF_apply, ENNReal.toReal_ofReal (div_nonneg (annRate_nonneg hβ hρ e s) hWpos.le),
    Function.comp_apply]
  ring

-- The sum over events splits into firings `(h, h')` and recoveries.
theorem sum_annRate_mul (s : AnnState d) (g : AnnState d → ℝ) :
    ∑ e, annRate β ρ e s * g (annSucc e s) =
      ∑ h ∈ s.2.filter (fun h => s.1 h.1 = 1), ∑ h' ∈ s.2.erase h,
          β / ((s.2.card : ℝ) - 1) * g (infectAt s.1 h'.1, erase₂ s.2 h h') +
        ∑ j ∈ univ.filter (fun j => s.1 j = 1), ρ * g (Function.update s.1 j 2, s.2) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · conv_lhs => rw [← sum_subset (subset_univ s.2) (fun h _ hh => sum_eq_zero fun h' _ => by
      simp [annRate, hh])]
    rw [sum_filter]
    refine sum_congr rfl fun h hhF => ?_
    simp only [annRate, annSucc]
    by_cases h1 : s.1 h.1 = 1
    · rw [ite_eq_left h1]
      rw [← sum_subset (subset_univ (s.2.erase h)) fun h' _ hh' => by
        rw [ite_eq_right (fun hc => hh' hc.2.2), zero_mul]]
      refine sum_congr rfl fun h' hh' => ?_
      rw [ite_eq_left ⟨hhF, h1, hh'⟩]
    · rw [ite_eq_right h1]
      exact sum_eq_zero fun h' _ => by rw [ite_eq_right fun hc => h1 hc.2.1, zero_mul]
  · rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    simp only [annRate, annSucc]
    split_ifs <;> simp

-- The total annealed rate: `β` per free infective half-edge and `ρ` per infective vertex, when
-- at least two half-edges are free.
theorem totalRate_annRate (s : AnnState d) (hF : 2 ≤ s.2.card) :
    totalRate (annRate β ρ) s = β * freeInf s + ρ * count 1 s.1 := by
  unfold totalRate
  have h := sum_annRate_mul (β := β) (ρ := ρ) s fun _ => 1
  simp only [mul_one] at h
  rw [h]
  have hcard : ∀ h ∈ s.2.filter (fun h => s.1 h.1 = 1),
      ∑ h' ∈ s.2.erase h, β / ((s.2.card : ℝ) - 1) = β := by
    intro h hh
    rw [sum_const, card_erase_of_mem (mem_filter.mp hh).1, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [show ((s.2.card : ℝ) - 1) ≠ 0 by
      have : (2 : ℝ) ≤ s.2.card := by exact_mod_cast hF
      linarith]
  rw [sum_congr rfl hcard, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, freeInf, count]
  ring

/-! ### Susceptible counts after one event -/

private theorem susc_infectAt (k : ℕ) (x : Fin n → Fin 3) (i : Fin n) (F : Finset (HalfEdge d)) :
    (susc k (infectAt x i, F) : ℝ) =
      susc k (x, F) - (if x i = 0 ∧ d i = k then 1 else 0) := by
  unfold susc infectAt
  dsimp only
  by_cases hi : x i = 0
  · rw [ite_eq_left hi, card_filter, card_filter, ← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_univ i)]
    have hrest : ∑ j ∈ univ.erase i, (if Function.update x i 1 j = 0 ∧ d j = k then 1 else 0) =
        ∑ j ∈ univ.erase i, (if x j = 0 ∧ d j = k then 1 else 0) :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [hrest]
    simp only [Function.update_self]
    by_cases hk : d i = k <;> simp [hi, hk]
  · rw [ite_eq_right hi]
    simp [hi]

private theorem susc_update_two (k : ℕ) {x : Fin n → Fin 3} {j : Fin n} (hj : x j = 1)
    (F : Finset (HalfEdge d)) : susc k (Function.update x j 2, F) = susc k (x, F) := by
  unfold susc
  congr 1
  ext i
  by_cases hij : i = j
  · subst hij; simp [hj]
  · simp [Function.update_of_ne hij]

/-- Under the invariant, the free half-edges other than an infective `h` that sit at
susceptible vertices of degree `k` number `k` times the susceptible vertices of degree `k`. -/
private theorem sum_partner_susc {s : AnnState d} (hs : AnnInv s) {h : HalfEdge d}
    (hh : s.1 h.1 = 1)
    (k : ℕ) :
    ∑ h' ∈ s.2.erase h, (if s.1 h'.1 = 0 ∧ d h'.1 = k then (1 : ℝ) else 0) =
      k * susc k s := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hset : (s.2.erase h).filter (fun h' => s.1 h'.1 = 0 ∧ d h'.1 = k) =
      univ.filter fun h' : HalfEdge d => s.1 h'.1 = 0 ∧ d h'.1 = k := by
    ext h'
    simp only [mem_filter, mem_erase, mem_univ, true_and]
    constructor
    · exact fun hc => hc.2
    · intro hc
      refine ⟨⟨fun e => ?_, hs.1 h' hc.1⟩, hc⟩
      rw [e, hh] at hc; exact absurd hc.1 (by decide)
  rw [hset, card_filter_halfEdge (fun i => s.1 i = 0 ∧ d i = k), susc,
    sum_congr rfl fun i hi => (mem_filter.mp hi).2.2, sum_const, smul_eq_mul]
  push_cast
  ring

/-! ### The deterministic survival products -/

/-- **Survival product.** For natural numbers `X₀`, `k` and `j`, the real number
`π_k(j) = ∏_{i < j} (1 - k / (X₀ - 2 i - 1))`, with Lean's convention `k / 0 = 0` for a zero
denominator.

Source: introduced here, for the proof of the small-outbreak theorem. -/
noncomputable def survProd (X₀ k j : ℕ) : ℝ :=
  ∏ i ∈ range j, (1 - (k : ℝ) / ((X₀ : ℝ) - 2 * i - 1))

theorem survProd_succ (X₀ k j : ℕ) :
    survProd X₀ k (j + 1) = survProd X₀ k j * (1 - (k : ℝ) / ((X₀ : ℝ) - 2 * j - 1)) := by
  rw [survProd, prod_range_succ]; rfl

theorem survProd_pos {X₀ k j : ℕ} (hj : (k : ℝ) + 1 < (X₀ : ℝ) - 2 * j) :
    0 < survProd X₀ k j := by
  refine prod_pos fun i hi => ?_
  have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast mem_range.mp hi
  have hden : (k : ℝ) < (X₀ : ℝ) - 2 * i - 1 := by linarith
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [sub_pos, div_lt_one (by linarith)]
  exact hden

/-- **Number of firings.** For an annealed state `(x, F)`, the number `(X₀ - |F|) / 2`, rounded
down, where `X₀` is the number of all half-edges.

Source: introduced here, for the proof of the small-outbreak theorem. -/
def fires (s : AnnState d) : ℕ := (Fintype.card (HalfEdge d) - s.2.card) / 2

theorem fires_cast {s : AnnState d} (hs : AnnInv s) :
    (Fintype.card (HalfEdge d) : ℝ) - 2 * fires s = s.2.card := by
  obtain ⟨m, hm⟩ := hs.2
  have hle : s.2.card ≤ Fintype.card (HalfEdge d) := card_le_univ _
  have hf : fires s = m := by unfold fires; omega
  rw [hf]
  have : Fintype.card (HalfEdge d) = s.2.card + 2 * m := by omega
  rw [this]; push_cast; ring

theorem fires_fire {s : AnnState d} {h h' : HalfEdge d} (hh : h ∈ s.2)
    (hh' : h' ∈ s.2.erase h) :
    fires (infectAt s.1 h'.1, erase₂ s.2 h h') = fires s + 1 := by
  unfold fires
  simp only [erase₂]
  have h1 : (s.2.erase h).card = s.2.card - 1 := card_erase_of_mem hh
  have h2 : ((s.2.erase h).erase h').card = (s.2.erase h).card - 1 := card_erase_of_mem hh'
  have hle : s.2.card ≤ Fintype.card (HalfEdge d) := card_le_univ _
  have h2le : 2 ≤ s.2.card := by
    have := card_pos.mpr ⟨h', hh'⟩; rw [h1] at this; omega
  rw [h2, h1]
  omega

/-- **Normalized count of susceptible vertices of degree `k`.** For `k ∈ ℕ` and an annealed state
`s`, the number of susceptible vertices of degree `k` (`susc k s`) divided by `π_k(j)`
(`survProd X₀ k j`), where `X₀` is the number of half-edges and `j = fires s`.

Source: introduced here, for the proof of the small-outbreak theorem. -/
noncomputable def suscRatio (k : ℕ) (s : AnnState d) : ℝ :=
  susc k s / survProd (Fintype.card (HalfEdge d)) k (fires s)

/-- **The susceptible ratio keeps its mean.** At a state with the invariant, at least
`k + 2` free half-edges and positive total rate, the mean of `suscRatio k` after one step of the
annealed chain is its value. -/
private theorem expect_annKernel_suscRatio {hβ : 0 ≤ β} {hρ : 0 ≤ ρ} {s : AnnState d}
    (hs : AnnInv s)
    (k : ℕ) (hF : k + 2 ≤ s.2.card) (hW : totalRate (annRate β ρ) s ≠ 0) :
    PMF.expect (annKernel hβ hρ s) (suscRatio k) = suscRatio k s := by
  set X₀ := Fintype.card (HalfEdge d)
  set j := fires s
  have hX : (X₀ : ℝ) - 2 * j = s.2.card := fires_cast hs
  have hFr : (k : ℝ) + 2 ≤ s.2.card := by exact_mod_cast hF
  have hπ : 0 < survProd X₀ k j := survProd_pos (by linarith)
  have hfac : 1 - (k : ℝ) / ((X₀ : ℝ) - 2 * j - 1) = ((s.2.card : ℝ) - 1 - k) / (s.2.card - 1) := by
    rw [show (X₀ : ℝ) - 2 * j - 1 = s.2.card - 1 by linarith]
    have hc1 : (s.2.card : ℝ) - 1 ≠ 0 := by linarith
    rw [eq_div_iff hc1, sub_mul, div_mul_cancel₀ _ hc1]
    ring
  have hfacpos : 0 < ((s.2.card : ℝ) - 1 - k) / (s.2.card - 1) :=
    div_pos (by linarith) (by linarith)
  have hπ1 : survProd X₀ k (j + 1) = survProd X₀ k j * (((s.2.card : ℝ) - 1 - k) /
      (s.2.card - 1)) := by rw [survProd_succ, hfac]
  rw [expect_annKernel hW, sum_annRate_mul, totalRate_annRate s (by omega)]
  -- the firings
  have hfire : ∀ h ∈ s.2.filter (fun h => s.1 h.1 = 1),
      ∑ h' ∈ s.2.erase h, β / ((s.2.card : ℝ) - 1) *
        suscRatio k (infectAt s.1 h'.1, erase₂ s.2 h h') = β * suscRatio k s := by
    intro h hh
    obtain ⟨hhF, hh1⟩ := mem_filter.mp hh
    have hrw : ∀ h' ∈ s.2.erase h, suscRatio k (infectAt s.1 h'.1, erase₂ s.2 h h') =
        ((susc k s : ℝ) - (if s.1 h'.1 = 0 ∧ d h'.1 = k then 1 else 0)) /
          survProd X₀ k (j + 1) := by
      intro h' hh'
      rw [suscRatio, fires_fire hhF hh', susc_infectAt]
      rfl
    rw [sum_congr rfl fun h' hh' => by rw [hrw h' hh'], ← mul_sum, ← sum_div, sum_sub_distrib,
      sum_partner_susc hs hh1, sum_const, card_erase_of_mem hhF, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one, hπ1, suscRatio]
    have h1 : (s.2.card : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (s.2.card : ℝ) - 1 - k ≠ 0 := by linarith
    have h3 : survProd X₀ k j ≠ 0 := hπ.ne'
    rw [show survProd (Fintype.card (HalfEdge d)) k (fires s) = survProd X₀ k j from rfl]
    field_simp
  -- the recoveries
  have hrec : ∀ v ∈ univ.filter (fun v => s.1 v = 1),
      ρ * suscRatio k (Function.update s.1 v 2, s.2) = ρ * suscRatio k s := by
    intro v hv
    have hv1 := (mem_filter.mp hv).2
    rw [suscRatio, suscRatio, susc_update_two k hv1]
    rfl
  rw [sum_congr rfl hfire, sum_congr rfl hrec, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, freeInf, count]
  have hW' : (β * ((s.2.filter fun h => s.1 h.1 = 1).card : ℝ) +
      ρ * ((univ.filter fun v => s.1 v = 1).card : ℝ)) ≠ 0 := by
    have := hW
    rwa [totalRate_annRate s (by omega), freeInf, count] at this
  rw [div_eq_iff hW']
  ring

/-! ### Second moments along the stopped chain -/

theorem totalRate_ne_zero_of_not_stopped (hβ : 0 < β) (hρ : 0 ≤ ρ) {Fmin : ℕ} (hFmin : 1 ≤ Fmin)
    {s : AnnState d} (hs : ¬ IsStopped Fmin s) : totalRate (annRate β ρ) s ≠ 0 := by
  unfold IsStopped at hs
  push Not at hs
  rw [totalRate_annRate s (by omega)]
  have h1 : (1 : ℝ) ≤ freeInf s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs.2
  have h2 : (0 : ℝ) ≤ count 1 s.1 := Nat.cast_nonneg _
  nlinarith [mul_nonneg hρ h2]

-- The mean number of free half-edges after one step: each firing removes two.
theorem expect_annKernel_card {hβ : 0 ≤ β} {hρ : 0 ≤ ρ} {s : AnnState d} (hF : 2 ≤ s.2.card)
    (hW : totalRate (annRate β ρ) s ≠ 0) :
    PMF.expect (annKernel hβ hρ s) (fun s' => (s'.2.card : ℝ)) =
      s.2.card - 2 * (β * freeInf s) / totalRate (annRate β ρ) s := by
  have hsum := sum_annRate_mul (β := β) (ρ := ρ) s (fun s' => (s'.2.card : ℝ))
  simp only at hsum
  rw [expect_annKernel hW, hsum]
  have hfire : ∀ h ∈ s.2.filter (fun h => s.1 h.1 = 1), ∑ h' ∈ s.2.erase h,
      β / ((s.2.card : ℝ) - 1) * ((infectAt s.1 h'.1, erase₂ s.2 h h').2.card : ℝ) =
        β * ((s.2.card : ℝ) - 2) := by
    intro h hh
    have hhF := (mem_filter.mp hh).1
    have hc : ∀ h' ∈ s.2.erase h, ((infectAt s.1 h'.1, erase₂ s.2 h h').2.card : ℝ) =
        (s.2.card : ℝ) - 2 := by
      intro h' hh'
      simp only [erase₂]
      rw [card_erase_of_mem hh', card_erase_of_mem hhF]
      have := card_pos.mpr ⟨h', hh'⟩
      rw [card_erase_of_mem hhF] at this
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      ring
    rw [sum_congr rfl fun h' hh' => by rw [hc h' hh'], sum_const, card_erase_of_mem hhF,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [show ((s.2.card : ℝ) - 1) ≠ 0 by
      have : (2 : ℝ) ≤ s.2.card := by exact_mod_cast hF
      linarith]
  rw [sum_congr rfl hfire, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hW' := hW
  rw [totalRate_annRate s hF] at hW' ⊢
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hW', freeInf, count]
  ring

/-- The one-step variance of a function that recoveries leave unchanged and firings move by
at most `C`. -/
private theorem expect_annKernel_sq_le {hβ : 0 ≤ β} {hρ : 0 ≤ ρ} {s : AnnState d}
    (hF : 2 ≤ s.2.card)
    (hW : totalRate (annRate β ρ) s ≠ 0) (g : AnnState d → ℝ) (C : ℝ)
    (hrec : ∀ v, s.1 v = 1 → g (Function.update s.1 v 2, s.2) = g s)
    (hfire : ∀ h ∈ s.2, s.1 h.1 = 1 → ∀ h' ∈ s.2.erase h,
      |g (infectAt s.1 h'.1, erase₂ s.2 h h') - g s| ≤ C) :
    PMF.expect (annKernel hβ hρ s) (fun s' => (g s' - g s) ^ 2) ≤
      C ^ 2 * (β * freeInf s) / totalRate (annRate β ρ) s := by
  have hWpos : 0 < totalRate (annRate β ρ) s :=
    lt_of_le_of_ne (sum_nonneg fun e _ => annRate_nonneg hβ hρ e s) (Ne.symm hW)
  have hc1 : (0 : ℝ) < (s.2.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s.2.card := by exact_mod_cast hF
    linarith
  have hsum := sum_annRate_mul (β := β) (ρ := ρ) s (fun s' => (g s' - g s) ^ 2)
  rw [expect_annKernel hW, hsum]
  have hrec' : ∑ j ∈ univ.filter (fun j => s.1 j = 1),
      ρ * (g (Function.update s.1 j 2, s.2) - g s) ^ 2 = 0 :=
    sum_eq_zero fun j hj => by rw [hrec j (mem_filter.mp hj).2]; ring
  rw [hrec', add_zero, div_le_div_iff_of_pos_right hWpos]
  calc ∑ h ∈ s.2.filter (fun h => s.1 h.1 = 1), ∑ h' ∈ s.2.erase h,
        β / ((s.2.card : ℝ) - 1) * (g (infectAt s.1 h'.1, erase₂ s.2 h h') - g s) ^ 2
      ≤ ∑ h ∈ s.2.filter (fun h => s.1 h.1 = 1), ∑ h' ∈ s.2.erase h,
        β / ((s.2.card : ℝ) - 1) * C ^ 2 := by
        refine sum_le_sum fun h hh => sum_le_sum fun h' hh' => ?_
        obtain ⟨hhF, hh1⟩ := mem_filter.mp hh
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hβ hc1.le)
        have := hfire h hhF hh1 h' hh'
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
    _ = C ^ 2 * (β * freeInf s) := by
        rw [sum_congr rfl fun h hh => by
          rw [sum_const, card_erase_of_mem (mem_filter.mp hh).1, nsmul_eq_mul,
            Nat.cast_sub (by omega), Nat.cast_one]]
        rw [sum_const, nsmul_eq_mul, freeInf]
        field_simp

-- **Second moment along the stopped chain.** Let `P` be closed under the stopped kernel. If, at
-- every unstopped state with `P`, `g` keeps its mean, recoveries leave `g` unchanged and firings
-- move it by at most `C`, then at the end of the stopped chain the mean of `(g - g s₀)²` is at
-- most `C² |F₀| / 2`.
theorem expect_stopFinal_sq_le (hβ : 0 < β) (hρ : 0 ≤ ρ) {Fmin : ℕ} (hFmin : 1 ≤ Fmin)
    (P : AnnState d → Prop)
    (hP : ∀ s, P s → ∀ s' ∈ (stopKernel hβ.le hρ Fmin s).support, P s')
    (g : AnnState d → ℝ) (C : ℝ)
    (hmart : ∀ s, P s → ¬ IsStopped Fmin s → PMF.expect (annKernel hβ.le hρ s) g = g s)
    (hrec : ∀ s, P s → ¬ IsStopped Fmin s →
      ∀ v, s.1 v = 1 → g (Function.update s.1 v 2, s.2) = g s)
    (hfire : ∀ s, P s → ¬ IsStopped Fmin s → ∀ h ∈ s.2, s.1 h.1 = 1 → ∀ h' ∈ s.2.erase h,
      |g (infectAt s.1 h'.1, erase₂ s.2 h h') - g s| ≤ C)
    (s₀ : AnnState d) (hs₀ : P s₀) :
    PMF.expect (stopFinal hβ.le hρ Fmin s₀) (fun s => (g s - g s₀) ^ 2) ≤
      C ^ 2 * s₀.2.card / 2 := by
  classical
  set c : AnnState d → ℝ := fun s => if IsStopped Fmin s then 0 else
    C ^ 2 * (β * freeInf s) / totalRate (annRate β ρ) s
  set Ψ : AnnState d → ℝ := fun s => C ^ 2 * s.2.card / 2
  have key := expect_sq_sub_add_le (stopKernel hβ.le hρ Fmin) P hP g c Ψ
    (fun s hs => by
      by_cases hst : IsStopped Fmin s
      · simp [stopKernel, hst, PMF.expect_pure]
      · simp only [stopKernel, hst, ite_false]; exact hmart s hs hst)
    (fun s hs => by
      by_cases hst : IsStopped Fmin s
      · simp [stopKernel, hst, PMF.expect_pure, c]
      · simp only [stopKernel, hst, ite_false, c]
        have hF : 2 ≤ s.2.card := by unfold IsStopped at hst; push Not at hst; omega
        exact expect_annKernel_sq_le hF (totalRate_ne_zero_of_not_stopped hβ hρ hFmin hst) g C
          (hrec s hs hst) (hfire s hs hst))
    (fun s hs => by
      by_cases hst : IsStopped Fmin s
      · simp [stopKernel, hst, PMF.expect_pure, c, Ψ]
      · simp only [stopKernel, hst, ite_false, c, Ψ]
        have hF : 2 ≤ s.2.card := by unfold IsStopped at hst; push Not at hst; omega
        have hW := totalRate_ne_zero_of_not_stopped hβ hρ hFmin hst
        have h1 : PMF.expect (annKernel hβ.le hρ s) (fun s' => C ^ 2 * (s'.2.card : ℝ) / 2) =
            C ^ 2 * PMF.expect (annKernel hβ.le hρ s) (fun s' => (s'.2.card : ℝ)) / 2 := by
          rw [PMF.expect_eq_sum, PMF.expect_eq_sum, mul_sum, sum_div]
          exact sum_congr rfl fun s' _ => by ring
        rw [h1, expect_annKernel_card hF hW]
        ring_nf
        exact le_rfl)
    s₀ hs₀ (annGrade s₀)
  have hΨ : 0 ≤ PMF.expect (iterLaw (stopKernel hβ.le hρ Fmin) (annGrade s₀) s₀) Ψ :=
    PMF.expect_nonneg fun s => by positivity
  have hΨ0 : Ψ s₀ = C ^ 2 * s₀.2.card / 2 := rfl
  unfold stopFinal absorbLaw
  linarith

/-! ### The susceptible ratios concentrate -/

theorem annInv_stopKernel {hβ : 0 ≤ β} {hρ : 0 ≤ ρ} {Fmin : ℕ} {s : AnnState d} (hs : AnnInv s)
    {s' : AnnState d} (hs' : s' ∈ (stopKernel hβ hρ Fmin s).support) : AnnInv s' := by
  by_cases hst : IsStopped Fmin s
  · simp only [stopKernel, hst, ite_true, PMF.mem_support_pure_iff] at hs'
    rw [hs']; exact hs
  · simp only [stopKernel, hst, ite_false] at hs'
    by_cases hW : totalRate (annRate β ρ) s = 0
    · rw [annKernel, jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ hW,
        PMF.mem_support_pure_iff] at hs'
      rw [hs']; exact hs
    · obtain ⟨e, he, rfl⟩ := mem_support_jumpPMF hW hs'
      exact annInv_annSucc hs he

theorem survProd_antitone {X₀ k J : ℕ} (hJ : (k : ℝ) + 1 < (X₀ : ℝ) - 2 * J) {j : ℕ}
    (hj : j ≤ J) : survProd X₀ k J ≤ survProd X₀ k j := by
  revert hJ
  induction J, hj using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ m hm ih =>
    intro hJ
    have hm' : (k : ℝ) + 1 < (X₀ : ℝ) - 2 * m := by push_cast at hJ; linarith
    rw [survProd_succ]
    have hpos := survProd_pos (X₀ := X₀) (k := k) (j := m) hm'
    have hden : (k : ℝ) < (X₀ : ℝ) - 2 * m - 1 := by linarith
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have hf1 : 1 - (k : ℝ) / ((X₀ : ℝ) - 2 * m - 1) ≤ 1 := by
      have := div_nonneg hk (by linarith : (0 : ℝ) ≤ (X₀ : ℝ) - 2 * m - 1)
      linarith
    have hf0 : 0 ≤ 1 - (k : ℝ) / ((X₀ : ℝ) - 2 * m - 1) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    calc survProd X₀ k m * (1 - (k : ℝ) / ((X₀ : ℝ) - 2 * m - 1)) ≤ survProd X₀ k m * 1 :=
          mul_le_mul_of_nonneg_left hf1 hpos.le
      _ = survProd X₀ k m := mul_one _
      _ ≤ survProd X₀ k j := ih hm'

/-- Under the invariant, the half-edges of susceptible vertices of degree `k` are free, so
`k S_k ≤ |F|`. -/
private theorem mul_susc_le {s : AnnState d} (hs : AnnInv s) (k : ℕ) :
    (k : ℝ) * susc k s ≤ s.2.card := by
  have h := card_filter_halfEdge (d := d) (fun i => s.1 i = 0 ∧ d i = k)
  rw [sum_congr rfl fun i hi => (mem_filter.mp hi).2.2, sum_const, smul_eq_mul] at h
  have hsub : (univ.filter fun h : HalfEdge d => s.1 h.1 = 0 ∧ d h.1 = k) ⊆ s.2 :=
    fun h hh => hs.1 h (mem_filter.mp hh).2.1
  have := card_le_card hsub
  rw [h, mul_comm] at this
  unfold susc
  exact_mod_cast this

/-- A firing moves the susceptible ratio by at most `2 / π_k(J)`. -/
private theorem abs_suscRatio_fire_le {s : AnnState d} (hs : AnnInv s) (k J : ℕ)
    (hJ : (k : ℝ) + 1 < (Fintype.card (HalfEdge d) : ℝ) - 2 * J) (hj : fires s + 1 ≤ J)
    (hX : 2 * k + 2 ≤ s.2.card) {h h' : HalfEdge d} (hhF : h ∈ s.2) (hh' : h' ∈ s.2.erase h) :
    |suscRatio k (infectAt s.1 h'.1, erase₂ s.2 h h') - suscRatio k s| ≤
      2 / survProd (Fintype.card (HalfEdge d)) k J := by
  set X₀ := Fintype.card (HalfEdge d)
  set j := fires s
  have hXr : (X₀ : ℝ) - 2 * j = s.2.card := fires_cast hs
  have hXk : (2 * k + 2 : ℝ) ≤ s.2.card := by exact_mod_cast hX
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hπ0 : 0 < survProd X₀ k j := survProd_pos (by linarith)
  have hπJ : 0 < survProd X₀ k J := survProd_pos hJ
  have hπ1le : survProd X₀ k J ≤ survProd X₀ k (j + 1) := survProd_antitone hJ hj
  have hπ1 : 0 < survProd X₀ k (j + 1) := lt_of_lt_of_le hπJ hπ1le
  have hrel : survProd X₀ k j - survProd X₀ k (j + 1) =
      survProd X₀ k j * k / ((s.2.card : ℝ) - 1) := by
    rw [survProd_succ, show (X₀ : ℝ) - 2 * j - 1 = s.2.card - 1 by linarith]
    ring
  have hval : suscRatio k (infectAt s.1 h'.1, erase₂ s.2 h h') =
      ((susc k s : ℝ) - (if s.1 h'.1 = 0 ∧ d h'.1 = k then 1 else 0)) /
        survProd X₀ k (j + 1) := by
    rw [suscRatio, fires_fire hhF hh', susc_infectAt]; rfl
  set w : ℝ := if s.1 h'.1 = 0 ∧ d h'.1 = k then 1 else 0
  have hw0 : 0 ≤ w := by simp only [w]; split_ifs <;> norm_num
  have hw1 : w ≤ 1 := by simp only [w]; split_ifs <;> norm_num
  set a : ℝ := (susc k s : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hak : (k : ℝ) * a ≤ s.2.card := mul_susc_le hs k
  have hc1 : (0 : ℝ) < (s.2.card : ℝ) - 1 := by linarith
  -- the increment
  have hΔ : suscRatio k (infectAt s.1 h'.1, erase₂ s.2 h h') - suscRatio k s =
      (a * k / ((s.2.card : ℝ) - 1) - w) / survProd X₀ k (j + 1) := by
    rw [hval, suscRatio]
    change (a - w) / survProd X₀ k (j + 1) - a / survProd X₀ k j = _
    have hπ0' : survProd X₀ k j ≠ 0 := hπ0.ne'
    have hπ1' : survProd X₀ k (j + 1) ≠ 0 := hπ1.ne'
    have hc1' : (s.2.card : ℝ) - 1 ≠ 0 := hc1.ne'
    have hrel' : survProd X₀ k (j + 1) = survProd X₀ k j * (1 - k / ((s.2.card : ℝ) - 1)) := by
      rw [mul_sub, mul_one, ← mul_div_assoc]; linarith
    have hck : (s.2.card : ℝ) - 1 - k ≠ 0 := by linarith
    have hfac : 1 - (k : ℝ) / ((s.2.card : ℝ) - 1) =
        ((s.2.card : ℝ) - 1 - k) / ((s.2.card : ℝ) - 1) := by
      field_simp
    rw [hrel', hfac]
    field_simp
    ring
  have hbig : a * k / ((s.2.card : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hc1]; nlinarith
  have hnn : 0 ≤ a * k / ((s.2.card : ℝ) - 1) := div_nonneg (mul_nonneg ha hk) hc1.le
  rw [hΔ, abs_div, abs_of_pos hπ1, div_le_div_iff₀ hπ1 hπJ]
  have habs : |a * k / ((s.2.card : ℝ) - 1) - w| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  calc |a * k / ((s.2.card : ℝ) - 1) - w| * survProd X₀ k J
      ≤ 2 * survProd X₀ k J := mul_le_mul_of_nonneg_right habs hπJ.le
    _ ≤ 2 * survProd X₀ k (j + 1) := by linarith

-- **The susceptible ratio concentrates.** Stopping once at most `X₀ - 2 J` half-edges are free,
-- with `2 k + 2 + 2 J ≤ X₀`, the mean square deviation of `suscRatio k` at the end of the stopped
-- chain is at most `(2 / π_k(J))² X₀ / 2`.
theorem expect_stopFinal_suscRatio_sq_le (hβ : 0 < β) (hρ : 0 ≤ ρ) (k J : ℕ)
    (hJ : 2 * k + 2 + 2 * J ≤ Fintype.card (HalfEdge d)) (s₀ : AnnState d) (hs₀ : AnnInv s₀) :
    PMF.expect (stopFinal hβ.le hρ (Fintype.card (HalfEdge d) - 2 * J) s₀)
        (fun s => (suscRatio k s - suscRatio k s₀) ^ 2) ≤
      (2 / survProd (Fintype.card (HalfEdge d)) k J) ^ 2 * s₀.2.card / 2 := by
  set X₀ := Fintype.card (HalfEdge d)
  have hJr : (k : ℝ) + 1 < (X₀ : ℝ) - 2 * J := by
    have : ((2 * k + 2 + 2 * J : ℕ) : ℝ) ≤ X₀ := by exact_mod_cast hJ
    push_cast at this; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hunstop : ∀ s : AnnState d, AnnInv s → ¬ IsStopped (X₀ - 2 * J) s →
      fires s + 1 ≤ J ∧ 2 * k + 2 ≤ s.2.card := by
    intro s hs hst
    unfold IsStopped at hst
    push Not at hst
    have hc := fires_cast hs
    have h1 : X₀ - 2 * J < s.2.card := hst.1
    have hle : s.2.card ≤ X₀ := card_le_univ _
    refine ⟨?_, by omega⟩
    have : (s.2.card : ℝ) > (X₀ : ℝ) - 2 * J := by
      have : ((X₀ - 2 * J : ℕ) : ℝ) < s.2.card := by exact_mod_cast h1
      rwa [Nat.cast_sub (by omega), Nat.cast_mul] at this
    have : (fires s : ℝ) < J := by linarith
    exact_mod_cast this
  refine expect_stopFinal_sq_le hβ hρ (by omega) AnnInv
    (fun s hs s' hs' => annInv_stopKernel hs hs')
    (suscRatio k) (2 / survProd X₀ k J) (fun s hs hst => ?_) (fun s hs hst v hv => ?_)
    (fun s hs hst h hhF hh1 h' hh' => ?_) s₀ hs₀
  · obtain ⟨-, hX⟩ := hunstop s hs hst
    exact expect_annKernel_suscRatio hs k (by omega)
      (totalRate_ne_zero_of_not_stopped hβ hρ (by omega) hst)
  · rw [suscRatio, suscRatio, susc_update_two k hv]; rfl
  · obtain ⟨hj, hX⟩ := hunstop s hs hst
    exact abs_suscRatio_fire_le hs k J hJr hj hX hhF hh'

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
