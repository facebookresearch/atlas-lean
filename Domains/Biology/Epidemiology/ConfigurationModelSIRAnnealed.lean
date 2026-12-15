/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIRReveal
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import MathlibExt.Probability.ProbabilityMassFunction.DifferenceLemma

/-!
# The annealed SIR chain on the configuration model

The *annealed chain* keeps only the vertex states `x` and the set `F` of free half-edges. A
free half-edge `h` at an infective vertex fires at rate `β` and picks its partner uniformly among
the other free half-edges; both leave `F`, and the partner's vertex is infected if it is
susceptible. An infective vertex recovers at rate `ρ`.

Averaged over a uniform matching `τ` of `F`, the extended chain of
`ConfigurationModelSIRReveal` has the annealed chain's final vertex states
(`map_absorbLaw_annKernel`): revealing the partner of `h` under a uniform matching gives a
uniform partner, and the rest of the matching is again uniform (`sum_matchingsOn_eq`,
`card_matchingsOn_eq_mul`).

This is the discrete form of the construction of the epidemic on the configuration model by
pairing half-edges as they are used (Janson, Luczak and Windridge 2014, arXiv:1308.5493v3,
Section 2, p. 5); the argument here, by strong induction on `2 S + I + |F|`, is not given
there.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset MathlibExt.Combinatorics.PerfectMatching MathlibExt.Probability.AbsorptionLaw
open MathlibExt.Probability.Process.EventJumpHold ProbabilityTheory
open scoped ENNReal

variable {n : ℕ} {d : Fin n → ℕ} {β ρ : ℝ}

/-- **States of the annealed chain.** For a degree sequence `d` on `n` vertices, a state of the
annealed chain is a pair `(x, F)` of vertex states `x : Fin n → Fin 3` (`0` susceptible, `1`
infective, `2` recovered) and a finite set `F` of half-edges, the free half-edges, which are not
yet paired.

Source: the vertex states and free half-edges of the epidemic with the edges revealed as it
spreads in [S. Janson, M. Luczak and P. Windridge, *Law of large numbers for the SIR epidemic on a
random graph with given degrees* (Section 2, p. 5)][janson2014sir]. -/
abbrev AnnState (d : Fin n → ℕ) : Type := (Fin n → Fin 3) × Finset (HalfEdge d)

/-- **Events of the annealed chain.** An event of the annealed chain is either a pair `(h, h')` of
half-edges, read as "`h` fires and is paired with `h'`", or a vertex `j`, read as "`j` recovers".

Source: the two kinds of transition of the epidemic with the edges revealed as it spreads in
[S. Janson, M. Luczak and P. Windridge, *Law of large numbers for the SIR epidemic on a random
graph with given degrees* (Section 2, p. 5)][janson2014sir]. -/
abbrev AnnEvent (d : Fin n → ℕ) : Type := (HalfEdge d × HalfEdge d) ⊕ Fin n

/-- **Rates of the annealed chain.** Let `β, ρ` be real numbers and `(x, F)` an annealed state.
The event `(h, h')` has rate `β / (|F| - 1)` if `h ∈ F`, the vertex of `h` is infective and
`h' ∈ F` with `h' ≠ h`, and rate `0` otherwise. The event "`j` recovers" has rate `ρ` if `x j = 1`
and `0` otherwise. So, when `|F| ≥ 2`, each free half-edge at an infective vertex fires at total
rate `β` and picks its partner uniformly among the other free half-edges.

Source: [S. Janson, M. Luczak and P. Windridge, *Law of large numbers for the SIR epidemic on a
random graph with given degrees* (Section 2, p. 5)][janson2014sir], whose epidemic with the edges
revealed as it spreads has these rates. -/
noncomputable def annRate (β ρ : ℝ) : AnnEvent d → AnnState d → ℝ
  | Sum.inl p, s => if p.1 ∈ s.2 ∧ s.1 p.1.1 = 1 ∧ p.2 ∈ s.2.erase p.1 then
      β / ((s.2.card : ℝ) - 1) else 0
  | Sum.inr j, s => if s.1 j = 1 then ρ else 0

/-- **Successor states of the annealed chain.** From `(x, F)`, the event `(h, h')` leads to
`(infectAt x i, F ∖ {h, h'})`, where `i` is the vertex of `h'` and `infectAt x i` is `x` with `i`
made infective if it was susceptible; the event "`j` recovers" leads to `(x', F)`, where `x'` is
`x` except that `x' j = 2`.

Source: [S. Janson, M. Luczak and P. Windridge, *Law of large numbers for the SIR epidemic on a
random graph with given degrees* (Section 2, p. 5)][janson2014sir], whose epidemic with the edges
revealed as it spreads makes these moves. -/
def annSucc : AnnEvent d → AnnState d → AnnState d
  | Sum.inl p, s => (infectAt s.1 p.2.1, erase₂ s.2 p.1 p.2)
  | Sum.inr j, s => (Function.update s.1 j 2, s.2)

private theorem one_lt_card_of_mem_erase {F : Finset (HalfEdge d)} {h h' : HalfEdge d}
    (hh : h ∈ F) (hh' : h' ∈ F.erase h) : (1 : ℝ) < F.card := by
  have h1 : 0 < (F.erase h).card := card_pos.mpr ⟨h', hh'⟩
  rw [card_erase_of_mem hh] at h1
  exact_mod_cast (by omega : 1 < F.card)

theorem annRate_nonneg (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (e : AnnEvent d) (s : AnnState d) :
    0 ≤ annRate β ρ e s := by
  rcases e with p | j
  · simp only [annRate]
    split_ifs with hc
    · exact div_nonneg hβ (by linarith [one_lt_card_of_mem_erase hc.1 hc.2.2])
    · exact le_rfl
  · simp only [annRate]; split_ifs <;> simp [hρ]

/-- **The annealed chain.** For `β, ρ ≥ 0`, the transition law of the annealed chain from a state
`s`: if the total rate of the events at `s` (`annRate`) is nonzero, the next state is the
successor (`annSucc`) of an event drawn with probability proportional to its rate; if it is zero,
the chain stays at `s` (`jumpPMF`).

Source: the jump chain of the continuous-time epidemic of [S. Janson, M. Luczak and
P. Windridge, *Law of large numbers for the SIR epidemic on a random graph with given degrees*
(Section 2, p. 5)][janson2014sir]; the jump chain is introduced here, for the proof of the
small-outbreak theorem. -/
noncomputable def annKernel (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) : AnnState d → PMF (AnnState d) :=
  jumpPMF (annRate β ρ) annSucc (annRate_nonneg hβ hρ)

/-- **Grade of an annealed state.** For an annealed state `(x, F)`, the number `2 S + I + |F|`,
where `S` and `I` are the numbers of susceptible and infective vertices of `x`.

Source: introduced here, for the proof of the small-outbreak theorem. -/
def annGrade (s : AnnState d) : ℕ := sirPotential s.1 + s.2.card

theorem annGrade_annSucc_lt {s : AnnState d} {e : AnnEvent d} (he : annRate β ρ e s ≠ 0) :
    annGrade (annSucc e s) < annGrade s := by
  rcases e with p | j
  · have hp : p.1 ∈ s.2 ∧ s.1 p.1.1 = 1 ∧ p.2 ∈ s.2.erase p.1 := by
      simp only [annRate] at he
      split_ifs at he with hc
      · exact hc
      · exact absurd rfl he
    have hcard : (erase₂ s.2 p.1 p.2).card < s.2.card := by
      calc (erase₂ s.2 p.1 p.2).card ≤ (s.2.erase p.1).card := card_erase_le
        _ < s.2.card := card_erase_lt_of_mem hp.1
    have := sirPotential_infectAt_le s.1 p.2.1
    simp only [annGrade, annSucc]
    omega
  · have hj : s.1 j = 1 := by
      by_contra hc; exact he (by simp [annRate, hc])
    have := sirPotential_update_two hj
    simp only [annGrade, annSucc]
    omega

theorem annKernel_isGraded (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) :
    IsGraded (annKernel (d := d) hβ hρ) annGrade := by
  intro s
  by_cases hW : totalRate (annRate β ρ) s = 0
  · exact Or.inl (jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ hW)
  · refine Or.inr fun s' hs' => ?_
    obtain ⟨e, he, rfl⟩ := mem_support_jumpPMF hW hs'
    exact annGrade_annSucc_lt he

private theorem extKernel_lt {hβ : 0 ≤ β} {hρ : 0 ≤ ρ} {s : ExtState d}
    (hW : totalRate (extRate β ρ) s ≠ 0) :
    ∀ s' ∈ (extKernel hβ hρ s).support, extGrade s' < extGrade s := by
  intro s' hs'
  obtain ⟨e, he, rfl⟩ := mem_support_jumpPMF hW hs'
  exact extGrade_extSucc_lt he

/-! ### The annealed and extended chains have the same total rate -/

/-- For a matching `τ` of `F`, the annealed and extended chains leave a state at the same total
rate. -/
private theorem totalRate_annRate_eq {x : Fin n → Fin 3} {F : Finset (HalfEdge d)}
    {τ : Equiv.Perm (HalfEdge d)} (hτ : τ ∈ matchingsOn F) :
    totalRate (annRate β ρ) (x, F) = totalRate (extRate β ρ) (x, F, τ) := by
  unfold totalRate
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  simp only [annRate, extRate]
  by_cases hh : h ∈ F ∧ x h.1 = 1
  · obtain ⟨hτF, hτne, -⟩ := (mem_matchingsOn.mp hτ).1 h hh.1
    have hcard := one_lt_card_of_mem_erase hh.1 (mem_erase.mpr ⟨hτne, hτF⟩)
    rw [ite_eq_left hh]
    simp only [hh, true_and]
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter,
      card_erase_of_mem hh.1, Nat.cast_sub (by exact_mod_cast hcard.le), Nat.cast_one]
    field_simp [show ((F.card : ℝ) - 1) ≠ 0 by linarith]
  · rw [ite_eq_right hh]
    exact sum_eq_zero fun h' _ => ite_eq_right fun hc => hh ⟨hc.1, hc.2.1⟩

/-! ### Averaging over a uniform matching -/

/-- The average of `g` under the uniform law on a nonempty finset. -/
private theorem sum_uniformFinset_mul {α : Type*} [Fintype α] {s : Finset α} (hs : s.Nonempty)
    (g : α → ℝ≥0∞) :
    ∑ a, PMF.uniformFinset s hs a * g a = (s.card : ℝ≥0∞)⁻¹ * ∑ a ∈ s, g a := by
  rw [mul_sum, ← sum_subset (subset_univ s) fun a _ ha => by
    simp [PMF.uniformFinset_apply, ha]]
  exact sum_congr rfl fun a ha => by simp [PMF.uniformFinset_apply, ha]

/-- **The partner of `h` under a uniform matching is uniform**, and given it the rest of the
matching is uniform: averaging `G (τ h) (τ * swap h (τ h))` over the matchings `τ` of `F`
gives the average over the partners `h' ∈ F ∖ {h}`, each with weight `1 / (|F| - 1)`, of the
average of `G h'` over the matchings of `F ∖ {h, h'}`. -/
private theorem inv_card_mul_sum_matchingsOn {F : Finset (HalfEdge d)} {h : HalfEdge d} (hh : h ∈ F)
    (hne : (matchingsOn F).Nonempty) (G : HalfEdge d → Equiv.Perm (HalfEdge d) → ℝ≥0∞) :
    ((matchingsOn F).card : ℝ≥0∞)⁻¹ *
        ∑ τ ∈ matchingsOn F, G (τ h) (τ * Equiv.swap h (τ h)) =
      ∑ h' ∈ F.erase h, ((F.card - 1 : ℕ) : ℝ≥0∞)⁻¹ *
        (((matchingsOn (erase₂ F h h')).card : ℝ≥0∞)⁻¹ *
          ∑ τ' ∈ matchingsOn (erase₂ F h h'), G h' τ') := by
  rw [sum_matchingsOn_eq hh, mul_sum]
  refine sum_congr rfl fun h' hh' => ?_
  have hne' : h' ≠ h := ne_of_mem_erase hh'
  have hh'F : h' ∈ F := mem_of_mem_erase hh'
  have hcard := card_matchingsOn_eq_mul hh hh'F hne'
  have hpos : 0 < (matchingsOn F).card := card_pos.mpr hne
  rw [hcard] at hpos ⊢
  have ha : (F.card - 1 : ℕ) ≠ 0 := fun h0 => by simp [h0] at hpos
  have hb : (matchingsOn (erase₂ F h h')).card ≠ 0 := fun h0 => by simp [h0] at hpos
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (by exact_mod_cast ha))
    (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc]
  congr 2
  refine sum_congr rfl fun τ' hτ' => ?_
  have hval := (mul_swap_mem_matchingsOn_of_erase₂ hτ' hh hh'F hne').2
  rw [hval, mul_assoc, Equiv.swap_mul_self, mul_one]

/-! ### The annealed chain is the average of the extended chain -/

-- The final vertex states of the extended chain.
private noncomputable def extFinal (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (s : ExtState d) :
    PMF (Fin n → Fin 3) :=
  (absorbLaw (extKernel hβ hρ) extGrade s).map Prod.fst

/-- **Final vertex states of the annealed chain.** For `β, ρ ≥ 0` and an annealed state `s`, the
law of the vertex states of the annealed chain after `annGrade s` steps from `s` (`absorbLaw`).

Source: introduced here, for the proof of the small-outbreak theorem. -/
noncomputable def annFinal (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (s : AnnState d) : PMF (Fin n → Fin 3) :=
  (absorbLaw (annKernel hβ hρ) annGrade s).map Prod.fst

private theorem extFinal_eq_bind {hβ : 0 ≤ β} {hρ : 0 ≤ ρ} {s : ExtState d}
    (hW : totalRate (extRate β ρ) s ≠ 0) :
    extFinal hβ hρ s = (eventPMF (extRate β ρ) (extRate_nonneg hβ hρ) s hW).bind
      fun e => extFinal hβ hρ (extSucc e s) := by
  unfold extFinal
  rw [absorbLaw_of_lt (extKernel_isGraded hβ hρ) (extKernel_lt hW)]
  simp only [extKernel, jumpPMF, dite_eq_right hW]
  rw [PMF.bind_map, PMF.map_bind]
  rfl

private theorem annFinal_eq_bind {hβ : 0 ≤ β} {hρ : 0 ≤ ρ} {s : AnnState d}
    (hW : totalRate (annRate β ρ) s ≠ 0) :
    annFinal hβ hρ s = (eventPMF (annRate β ρ) (annRate_nonneg hβ hρ) s hW).bind
      fun e => annFinal hβ hρ (annSucc e s) := by
  unfold annFinal
  have hlt : ∀ s' ∈ (annKernel hβ hρ s).support, annGrade s' < annGrade s := by
    intro s' hs'
    obtain ⟨e, he, rfl⟩ := mem_support_jumpPMF hW hs'
    exact annGrade_annSucc_lt he
  rw [absorbLaw_of_lt (annKernel_isGraded hβ hρ) hlt]
  simp only [annKernel, jumpPMF, dite_eq_right hW]
  rw [PMF.bind_map, PMF.map_bind]
  rfl

private theorem ofReal_div_card_sub_one {F : Finset (HalfEdge d)} (hF : (1 : ℝ) < F.card) (a W : ℝ)
    (ha : 0 ≤ a) (hW : 0 < W) :
    ENNReal.ofReal (a / ((F.card : ℝ) - 1) / W) =
      ENNReal.ofReal (a / W) * ((F.card - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hpos : (0 : ℝ) < (F.card : ℝ) - 1 := by linarith
  have hcast : ((F.card - 1 : ℕ) : ℝ) = (F.card : ℝ) - 1 := by
    rw [Nat.cast_sub (by exact_mod_cast hF.le), Nat.cast_one]
  rw [show a / ((F.card : ℝ) - 1) / W = a / W * ((F.card : ℝ) - 1)⁻¹ by ring,
    ENNReal.ofReal_mul (div_nonneg ha hW.le), ENNReal.ofReal_inv_of_pos hpos, ← hcast,
    ENNReal.ofReal_natCast]

/-- **The annealed chain is the extended chain averaged over a uniform matching.** For an
annealed state `(x, F)` whose free half-edges have a perfect matching, the final vertex states of
the annealed chain have the law of the final vertex states of the extended chain started at
`(x, F, τ)` for a uniform matching `τ` of `F`. -/
private theorem annFinal_eq_bind_uniform (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (s : AnnState d)
    (hne : (matchingsOn s.2).Nonempty) :
    annFinal hβ hρ s =
      (PMF.uniformFinset (matchingsOn s.2) hne).bind fun τ => extFinal hβ hρ (s.1, s.2, τ) := by
  induction hN : annGrade s using Nat.strong_induction_on generalizing s with
  | _ N ih =>
  obtain ⟨x, F⟩ := s
  simp only at hne ⊢
  have htot : ∀ τ ∈ matchingsOn F,
      totalRate (extRate β ρ) (x, F, τ) = totalRate (annRate β ρ) (x, F) :=
    fun τ hτ => (totalRate_annRate_eq hτ).symm
  by_cases hW : totalRate (annRate β ρ) (x, F) = 0
  · have hA : annFinal hβ hρ (x, F) = PMF.pure x := by
      unfold annFinal
      rw [absorbLaw_of_pure (show annKernel hβ hρ (x, F) = PMF.pure (x, F) from
        jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ hW), PMF.pure_map]
    rw [hA]
    ext z
    rw [PMF.bind_apply, tsum_fintype, sum_uniformFinset_mul]
    have hE : ∀ τ ∈ matchingsOn F, extFinal hβ hρ (x, F, τ) = PMF.pure x := by
      intro τ hτ
      unfold extFinal
      rw [absorbLaw_of_pure (show extKernel hβ hρ (x, F, τ) = PMF.pure (x, F, τ) from
        jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ (by rw [htot τ hτ, hW])), PMF.pure_map]
    rw [sum_congr rfl fun τ hτ => by rw [hE τ hτ], sum_const, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast (card_pos.mpr hne).ne')
        (ENNReal.natCast_ne_top _), one_mul]
  · have hWpos : 0 < totalRate (annRate β ρ) (x, F) :=
      lt_of_le_of_ne (sum_nonneg fun e _ => annRate_nonneg hβ hρ e _) (Ne.symm hW)
    set Wt := totalRate (annRate β ρ) (x, F) with hWt
    rw [annFinal_eq_bind hW]
    ext z
    rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype, sum_uniformFinset_mul]
    -- expand the extended chain one step at each matching
    have hR : ∀ τ ∈ matchingsOn F, extFinal hβ hρ (x, F, τ) z =
        ∑ e, ENNReal.ofReal (extRate β ρ e (x, F, τ) / Wt) *
          extFinal hβ hρ (extSucc e (x, F, τ)) z := by
      intro τ hτ
      have hW' : totalRate (extRate β ρ) (x, F, τ) ≠ 0 := by rw [htot τ hτ]; exact hW
      rw [extFinal_eq_bind hW', PMF.bind_apply, tsum_fintype]
      refine sum_congr rfl fun e _ => ?_
      rw [eventPMF_apply, htot τ hτ]
    rw [sum_congr rfl hR]
    -- expand the annealed successors by the induction hypothesis
    have hL : ∀ e, eventPMF (annRate β ρ) (annRate_nonneg hβ hρ) (x, F) hW e *
        annFinal hβ hρ (annSucc e (x, F)) z =
        ENNReal.ofReal (annRate β ρ e (x, F) / Wt) *
          (((matchingsOn (annSucc e (x, F)).2).card : ℝ≥0∞)⁻¹ *
            ∑ τ' ∈ matchingsOn (annSucc e (x, F)).2,
              extFinal hβ hρ ((annSucc e (x, F)).1, (annSucc e (x, F)).2, τ') z) := by
      intro e
      rw [eventPMF_apply]
      by_cases he : annRate β ρ e (x, F) = 0
      · simp [he]
      · have hne' : (matchingsOn (annSucc e (x, F)).2).Nonempty := by
          rcases e with ⟨h, h'⟩ | j
          · have hp : h ∈ F ∧ x h.1 = 1 ∧ h' ∈ F.erase h := by
              simp only [annRate] at he
              split_ifs at he with hc
              · exact hc
              · exact absurd rfl he
            have hcard := card_matchingsOn_eq_mul hp.1 (mem_of_mem_erase hp.2.2)
              (ne_of_mem_erase hp.2.2)
            have hpos := card_pos.mpr hne
            rw [hcard] at hpos
            exact card_pos.mp (Nat.pos_of_mul_pos_left hpos)
          · exact hne
        rw [ih _ (hN ▸ annGrade_annSucc_lt he) _ hne' rfl, PMF.bind_apply, tsum_fintype,
          sum_uniformFinset_mul]
    rw [sum_congr rfl fun e _ => hL e]
    -- split both sides into firings and recoveries
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sum_type, sum_add_distrib, mul_add]
    congr 1
    · -- firings
      conv_rhs => rw [sum_comm, mul_sum]
      refine sum_congr rfl fun h _ => ?_
      simp only [extRate, extSucc, annRate, annSucc]
      by_cases hh : h ∈ F ∧ x h.1 = 1
      · simp only [hh, and_self, ite_true, true_and]
        have key := inv_card_mul_sum_matchingsOn hh.1 hne
          (fun h' τ' => extFinal hβ hρ (infectAt x h'.1, erase₂ F h h', τ') z)
        beta_reduce at key
        rw [show ((matchingsOn F).card : ℝ≥0∞)⁻¹ * ∑ τ ∈ matchingsOn F, ENNReal.ofReal (β / Wt) *
            extFinal hβ hρ (infectAt x (τ h).1, erase₂ F h (τ h), τ * Equiv.swap h (τ h)) z =
            ENNReal.ofReal (β / Wt) * (((matchingsOn F).card : ℝ≥0∞)⁻¹ *
              ∑ τ ∈ matchingsOn F, extFinal hβ hρ
                (infectAt x (τ h).1, erase₂ F h (τ h), τ * Equiv.swap h (τ h)) z) by
          simp only [mul_sum]; exact sum_congr rfl fun τ _ => by ring, key, mul_sum]
        rw [← sum_subset (subset_univ (F.erase h)) fun h' _ hh' => by simp [hh']]
        refine sum_congr rfl fun h' hh' => ?_
        rw [ite_eq_left hh', ofReal_div_card_sub_one (one_lt_card_of_mem_erase hh.1 hh') β Wt hβ
          hWpos]
        ring
      · have hno : ∀ h' : HalfEdge d, ¬(h ∈ F ∧ x h.1 = 1 ∧ h' ∈ F.erase h) :=
          fun h' hc => hh ⟨hc.1, hc.2.1⟩
        simp only [hno, hh, ite_false, zero_div, ENNReal.ofReal_zero, zero_mul, sum_const_zero,
          mul_zero]
    · -- recoveries
      conv_rhs => rw [sum_comm, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [extRate, extSucc, annRate, annSucc]
      simp only [mul_sum]
      exact sum_congr rfl fun τ _ => by ring

/-! ### The epidemic on the configuration multigraph is the annealed chain -/

section Wiring

variable {M : Fin n → Fin n → ℕ}

/-- The last state under the prefix law `ctmcJumpPath` is the law after `k` steps of the jump
kernel. -/
private theorem map_getLastD_ctmcJumpPath (hQ : IsRateMatrix (sirRateMatrix M β ρ)) (k : ℕ)
    (x : Fin n → Fin 3) :
    (ctmcJumpPath hQ k x).map (fun l => l.getLastD x) = iterLaw hQ.ctmcJumpPMF k x := by
  induction k generalizing x with
  | zero => simp [ctmcJumpPath, iterLaw, PMF.pure_map]
  | succ k ih =>
    rw [ctmcJumpPath_succ, PMF.map_bind, iterLaw]
    refine bind_congr_support _ fun j _ => ?_
    rw [PMF.map_comp, ← ih j, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine bind_congr_support _ fun l hl => ?_
    obtain ⟨hlen, -, -⟩ := chain'_of_ctmcJumpPath_ne_zero hQ ((PMF.mem_support_iff _ _).mp hl)
    have hne : l ≠ [] := by intro h; simp [h] at hlen
    change PMF.pure ((x :: l).getLastD x) = PMF.pure (l.getLastD j)
    rw [List.getLastD_cons, List.getLastD_eq_getLast?, List.getLastD_eq_getLast?,
      List.getLast?_eq_some_getLast hne, Option.getD_some, Option.getD_some]

variable [MeasurableSpace (Fin n → Fin 3)] [DiscreteMeasurableSpace (Fin n → Fin 3)]

/-- For a fixed multigraph, the probability that the final number of susceptibles has `G` is the
mass that the absorption law of the jump chain gives to `G ∘ count 0`. -/
private theorem ctmcInputMeasure_real_eq_absorbLaw (hQ : IsRateMatrix (sirRateMatrix M β ρ))
    (x₀ : Fin n → Fin 3) (G : ℕ → Prop) :
    (ctmcInputMeasure hQ).real
        {ω | G (finalSusceptible (ctmcPath (sirRateMatrix M β ρ) x₀ ω))} =
      ((absorbLaw hQ.ctmcJumpPMF sirPotential x₀).toOuterMeasure
        {y | G (count 0 y)}).toReal := by
  classical
  rw [MeasureTheory.measureReal_def, ctmcInputMeasure_finalSusceptible,
    ctmcInputMeasure_count_ctmcJumpChain]
  congr 1
  rw [absorbLaw, ← iterLaw_eq_of_le (ctmcJumpPMF_isGraded hQ) (sirPotential_le x₀),
    ← map_getLastD_ctmcJumpPath, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun l => ?_
  simp [Set.indicator]

end Wiring

-- The perfect matchings of all half-edges are the matchings of `univ`.
theorem mem_matchingsOn_univ (τ : Equiv.Perm (HalfEdge d)) :
    τ ∈ matchingsOn (univ : Finset (HalfEdge d)) ↔ ∀ h, τ h ≠ h ∧ τ (τ h) = h := by
  rw [mem_matchingsOn]
  constructor
  · intro hτ h; exact ((hτ.1 h (mem_univ h)).2)
  · intro hτ; exact ⟨fun h _ => ⟨mem_univ _, hτ h⟩, fun h hh => absurd (mem_univ h) hh⟩

/-- **The epidemic on the configuration multigraph as the annealed chain.** Let `d` be a degree
sequence whose half-edges have a perfect matching, let `β, ρ ≥ 0`, let `x₀` be initial vertex
states and let `G` be a property of natural numbers. Then the probability, on the configuration
multigraph (`simple = false`), that the final number `S_∞` of susceptible vertices has `G`
equals the probability that the final vertex states of the annealed chain started from
`(x₀, all half-edges)` (`annFinal`) have a number of susceptible vertices with `G`. (`hQ` records
that each epidemic rate matrix is a rate matrix.)

Source: derived here, by revealing the matching one pair at a time as half-edges fire.
[S. Janson, M. Luczak and P. Windridge, *Law of large numbers for the SIR epidemic on a random
graph with given degrees* (Section 2, p. 5)][janson2014sir] state without proof that revealing
the edges as the epidemic spreads gives the vertex counts the same law as running the epidemic on
a multigraph drawn first. -/
theorem epidemicProb_false_eq_annFinal (hβ : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hQ : ∀ σ : Matching d, IsRateMatrix (sirRateMatrix (mult σ) β ρ)) (x₀ : Fin n → Fin 3)
    (G : ℕ → Prop) (hne : (matchingsOn (univ : Finset (HalfEdge d))).Nonempty) :
    epidemicProb d false β ρ hQ x₀ (fun path => G (finalSusceptible path)) =
      ((annFinal (d := d) hβ hρ (x₀, univ)).toOuterMeasure {y | G (count 0 y)}).toReal := by
  classical
  unfold epidemicProb
  simp only [Bool.false_eq_true, false_implies, ite_true]
  rw [show (univ.filter fun _ : Matching d => True) = univ from
    filter_true_of_mem fun _ _ => trivial]
  have hP : ∀ σ : Matching d, (ctmcInputMeasure (hQ σ)).real
      {ω | G (finalSusceptible fun t => ctmcPath (sirRateMatrix (mult σ) β ρ) x₀ ω t)} =
      ((extFinal hβ hρ (x₀, univ, σ.1)).toOuterMeasure {y | G (count 0 y)}).toReal := by
    intro σ
    rw [extFinal, map_absorbLaw_extKernel hβ hρ σ (hQ σ) _ (extInv_start σ x₀)]
    exact ctmcInputMeasure_real_eq_absorbLaw (hQ σ) x₀ G
  rw [sum_congr rfl fun σ _ => hP σ]
  rw [annFinal_eq_bind_uniform hβ hρ (x₀, univ) hne, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    sum_uniformFinset_mul]
  simp only
  have hsum : ∀ f : Equiv.Perm (HalfEdge d) → ℝ≥0∞,
      ∑ τ ∈ matchingsOn (univ : Finset (HalfEdge d)), f τ = ∑ σ : Matching d, f σ.1 :=
    fun f => sum_subtype _ mem_matchingsOn_univ f
  have hcard : (univ : Finset (Matching d)).card =
      (matchingsOn (univ : Finset (HalfEdge d))).card := by
    rw [card_eq_sum_ones, card_eq_sum_ones (matchingsOn _),
      sum_subtype _ mem_matchingsOn_univ (fun _ => 1)]
  rw [hsum fun τ => (extFinal hβ hρ (x₀, univ, τ)).toOuterMeasure {y | G (count 0 y)}, hcard,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum
      fun σ _ => PMF.toOuterMeasure_ne_top _ _,
    div_eq_inv_mul]

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
