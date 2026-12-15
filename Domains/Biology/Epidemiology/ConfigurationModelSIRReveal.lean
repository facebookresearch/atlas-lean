/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIRJumpPrefix
public import MathlibExt.Combinatorics.PerfectMatchingReveal
public import MathlibExt.Probability.ProbabilityMassFunction.AbsorptionLaw
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold

/-!
# The SIR epidemic on a fixed matching, with the edges revealed as they are used

For a fixed perfect matching `σ` of the half-edges, the *extended chain* keeps, besides the
vertex states `x`, the set `F` of free (unrevealed) half-edges and the matching `τ` of `F`. Each
free half-edge at an infective vertex fires at rate `β`: it and its partner `τ h` leave `F`, and
the partner's vertex is infected if it is susceptible. Each infective vertex recovers at rate
`ρ`. A firing whose partner is not susceptible changes only `F` and `τ`: a silent step.

The invariant `ExtInv σ` says that every half-edge at a currently susceptible vertex is free and
that `τ` is a matching of `F` agreeing with `σ` on `F`. Under it, every current
susceptible–infective edge of `σ` is free, so the steps that change `x` have exactly the
quenched rates `β · e(i, I)` and `ρ`. Hence the final vertex states of the extended chain have
the law of the final state of the quenched jump chain (`map_absorbLaw_extKernel`).

This decomposition is the discrete form of the edge revealing used by Janson, Luczak and
Windridge (2014, arXiv:1308.5493v3, Section 2, p. 5); the argument here, by strong induction on
`2 S + I + |F|`, is not given there.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset MathlibExt.Combinatorics.PerfectMatching MathlibExt.Probability.AbsorptionLaw
open MathlibExt.Probability.Process.EventJumpHold ProbabilityTheory
open scoped ENNReal

variable {n : ℕ} {d : Fin n → ℕ} {β ρ : ℝ}

/-! ### The extended chain -/

/-- **States of the extended chain.** For a degree sequence `d` on `n` vertices, a state of the
extended chain is a triple `(x, F, τ)` of vertex states `x : Fin n → Fin 3` (`0` susceptible, `1`
infective, `2` recovered), a finite set `F` of half-edges, the free half-edges, and a permutation
`τ` of the half-edges.

Source: introduced here, for the proof of the small-outbreak theorem. -/
abbrev ExtState (d : Fin n → ℕ) : Type :=
  (Fin n → Fin 3) × Finset (HalfEdge d) × Equiv.Perm (HalfEdge d)

/-- **Events of the extended chain.** An event of the extended chain is either a half-edge `h`,
read as "`h` fires", or a vertex `j`, read as "`j` recovers".

Source: introduced here, for the proof of the small-outbreak theorem. -/
abbrev ExtEvent (d : Fin n → ℕ) : Type := HalfEdge d ⊕ Fin n

/-- **Rates of the extended chain.** Let `β, ρ` be real numbers and `(x, F, τ)` an extended state.
The event "`h` fires" has rate `β` if `h ∈ F` and the vertex of `h` is infective, and `0`
otherwise; the event "`j` recovers" has rate `ρ` if `x j = 1`, and `0` otherwise.

Source: introduced here, for the proof of the small-outbreak theorem. -/
def extRate (β ρ : ℝ) : ExtEvent d → ExtState d → ℝ
  | Sum.inl h, s => if h ∈ s.2.1 ∧ s.1 h.1 = 1 then β else 0
  | Sum.inr j, s => if s.1 j = 1 then ρ else 0

/-- **Infecting a vertex.** For vertex states `x : Fin n → Fin 3` and a vertex `i`, the vertex
states `x` with `i` made infective (state `1`) if `x i = 0`, and `x` itself otherwise.

Source: introduced here, for the proof of the small-outbreak theorem. -/
def infectAt (x : Fin n → Fin 3) (i : Fin n) : Fin n → Fin 3 :=
  if x i = 0 then Function.update x i 1 else x

/-- **Successor states of the extended chain.** From `(x, F, τ)`, the event "`h` fires" leads to
`(infectAt x i, F ∖ {h, τ h}, τ ∘ (h τh))`, where `i` is the vertex of `τ h` and `(h τh)` is the
transposition of `h` and `τ h`; the event "`j` recovers" leads to `(x', F, τ)`, where `x'` is `x`
except that `x' j = 2`.

Source: introduced here, for the proof of the small-outbreak theorem. -/
def extSucc : ExtEvent d → ExtState d → ExtState d
  | Sum.inl h, s => (infectAt s.1 (s.2.2 h).1, erase₂ s.2.1 h (s.2.2 h),
      s.2.2 * Equiv.swap h (s.2.2 h))
  | Sum.inr j, s => (Function.update s.1 j 2, s.2.1, s.2.2)

theorem extRate_nonneg (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (e : ExtEvent d) (s : ExtState d) :
    0 ≤ extRate β ρ e s := by
  cases e <;> simp only [extRate] <;> split_ifs <;> simp [hβ, hρ]

/-- **The extended chain.** For `β, ρ ≥ 0`, the transition law of the extended chain from a state
`s`: if the total rate of the events at `s` (`extRate`) is nonzero, the next state is the
successor (`extSucc`) of an event drawn with probability proportional to its rate; if it is zero,
the chain stays at `s` (`jumpPMF`).

Source: introduced here, for the proof of the small-outbreak theorem. -/
noncomputable def extKernel (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) : ExtState d → PMF (ExtState d) :=
  jumpPMF (extRate β ρ) extSucc (extRate_nonneg hβ hρ)

/-- **Grade of an extended state.** For an extended state `(x, F, τ)`, the number `2 S + I + |F|`,
where `S` and `I` are the numbers of susceptible and infective vertices of `x`.

Source: introduced here, for the proof of the small-outbreak theorem. -/
def extGrade (s : ExtState d) : ℕ := sirPotential s.1 + s.2.1.card

/-! ### Potentials after one event -/

private theorem sirPotential_update_one {x : Fin n → Fin 3} {i : Fin n} (hi : x i = 0) :
    sirPotential (Function.update x i 1) + 1 = sirPotential x :=
  (sir_real_step (Or.inl ⟨i, hi, rfl⟩)).1

theorem sirPotential_update_two {x : Fin n → Fin 3} {j : Fin n} (hj : x j = 1) :
    sirPotential (Function.update x j 2) + 1 = sirPotential x :=
  (sir_real_step (Or.inr ⟨j, hj, rfl⟩)).1

theorem sirPotential_infectAt_le (x : Fin n → Fin 3) (i : Fin n) :
    sirPotential (infectAt x i) ≤ sirPotential x := by
  unfold infectAt
  split_ifs with hi
  · have := sirPotential_update_one hi; omega
  · exact le_rfl

theorem extKernel_isGraded (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) :
    IsGraded (extKernel (d := d) hβ hρ) extGrade := by
  intro s
  by_cases hW : totalRate (extRate β ρ) s = 0
  · exact Or.inl (jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ hW)
  · refine Or.inr fun s' hs' => ?_
    obtain ⟨e, he, rfl⟩ := mem_support_jumpPMF hW hs'
    rcases e with h | j
    · have hh : h ∈ s.2.1 ∧ s.1 h.1 = 1 := by
        by_contra hc; exact he (by simp [extRate, hc])
      have hcard : (erase₂ s.2.1 h (s.2.2 h)).card < s.2.1.card := by
        calc (erase₂ s.2.1 h (s.2.2 h)).card ≤ (s.2.1.erase h).card := card_erase_le
          _ < s.2.1.card := card_erase_lt_of_mem hh.1
      have := sirPotential_infectAt_le s.1 (s.2.2 h).1
      simp only [extGrade, extSucc]
      omega
    · have hj : s.1 j = 1 := by
        by_contra hc; exact he (by simp [extRate, hc])
      have := sirPotential_update_two hj
      simp only [extGrade, extSucc]
      omega

/-! ### The invariant -/

/-- **The invariant of the extended chain.** For a perfect matching `σ` of the half-edges, an
extended state `(x, F, τ)` satisfies it when every half-edge at a susceptible vertex is in `F`,
`τ` is a perfect matching of `F` (`matchingsOn F`), and `τ h = σ h` for every `h ∈ F`.

Source: introduced here, for the proof of the small-outbreak theorem. -/
def ExtInv (σ : Matching d) (s : ExtState d) : Prop :=
  (∀ h : HalfEdge d, s.1 h.1 = 0 → h ∈ s.2.1) ∧ s.2.2 ∈ matchingsOn s.2.1 ∧
    ∀ h ∈ s.2.1, s.2.2 h = σ.1 h

-- The start state `(x₀, all half-edges, σ)` satisfies the invariant.
theorem extInv_start (σ : Matching d) (x₀ : Fin n → Fin 3) :
    ExtInv σ (x₀, univ, σ.1) := by
  refine ⟨fun h _ => mem_univ h, ?_, fun h _ => rfl⟩
  rw [mem_matchingsOn]
  exact ⟨fun a _ => ⟨mem_univ _, (σ.2 a).1, (σ.2 a).2⟩, fun a ha => absurd (mem_univ a) ha⟩

theorem infectAt_eq_zero {x : Fin n → Fin 3} {i w : Fin n} (h : infectAt x i w = 0) :
    x w = 0 ∧ (x i = 0 → w ≠ i) := by
  unfold infectAt at h
  split_ifs at h with hi
  · by_cases hw : w = i
    · subst hw; simp at h
    · rw [Function.update_of_ne hw] at h; exact ⟨h, fun _ => hw⟩
  · exact ⟨h, fun h' => absurd h' hi⟩

/-- Every event with positive rate keeps the invariant. -/
private theorem extInv_extSucc {σ : Matching d} {s : ExtState d} (hs : ExtInv σ s) {e : ExtEvent d}
    (he : extRate β ρ e s ≠ 0) : ExtInv σ (extSucc e s) := by
  obtain ⟨hsus, hτ, hag⟩ := hs
  rcases e with h | j
  · have hh : h ∈ s.2.1 ∧ s.1 h.1 = 1 := by
      by_contra hc; exact he (by simp [extRate, hc])
    have hτh := (mem_matchingsOn.mp hτ).1 h hh.1
    refine ⟨fun g hg => ?_, mul_swap_mem_matchingsOn_erase₂ hτ hh.1 rfl, fun g hg => ?_⟩
    · simp only [extSucc] at hg ⊢
      obtain ⟨hg0, hgi⟩ := infectAt_eq_zero hg
      have hgF := hsus g hg0
      have hgh : g ≠ h := fun e => by rw [e, hh.2] at hg0; exact absurd hg0 (by decide)
      have hgh' : g ≠ s.2.2 h := by
        intro e
        have hv : g.1 = (s.2.2 h).1 := by rw [e]
        exact hgi (hv ▸ hg0) hv
      simp [erase₂, hgh, hgh', hgF]
    · simp only [extSucc, erase₂, mem_erase] at hg ⊢
      obtain ⟨hgh', hgh, hgF⟩ := hg
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hgh hgh']
      exact hag g hgF
  · refine ⟨fun g hg => ?_, hτ, hag⟩
    simp only [extSucc] at hg ⊢
    by_cases hgj : g.1 = j
    · rw [hgj, Function.update_self] at hg; exact absurd hg (by decide)
    · rw [Function.update_of_ne hgj] at hg; exact hsus g hg

/-! ### The state-changing rates are the quenched rates -/

/-- The multiplicity matrix of a matching is symmetric. -/
private theorem mult_comm (σ : Matching d) (i j : Fin n) : mult σ i j = mult σ j i := by
  unfold mult
  refine card_nbij' (fun h => σ.1 h) (fun h => σ.1 h) (fun h hh => ?_) (fun h hh => ?_)
    (fun h _ => (σ.2 h).2) (fun h _ => (σ.2 h).2)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hh ⊢
    rw [(σ.2 h).2]; exact ⟨hh.2, hh.1⟩
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hh ⊢
    rw [(σ.2 h).2]; exact ⟨hh.2, hh.1⟩

/-- `∑_j [x_j = 1] M_{ij}` counts the half-edges at infective vertices matched into `i`. -/
private theorem sum_mult_eq (σ : Matching d) (x : Fin n → Fin 3) (i : Fin n) :
    ∑ j, (if x j = 1 then (mult σ i j : ℝ) else 0) =
      ∑ h : HalfEdge d, (if x h.1 = 1 ∧ (σ.1 h).1 = i then (1 : ℝ) else 0) := by
  have hj : ∀ j, (if x j = 1 then (mult σ i j : ℝ) else 0) =
      ∑ h : HalfEdge d, (if h.1 = j ∧ x j = 1 ∧ (σ.1 h).1 = i then (1 : ℝ) else 0) := by
    intro j
    rw [mult_comm, mult, card_filter]
    push_cast
    by_cases hx : x j = 1
    · simp only [hx, true_and, ite_true]
    · simp [hx]
  rw [sum_congr rfl fun j _ => hj j, sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_eq_single h.1 (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

/-- Under the invariant, a half-edge at an infective vertex whose partner is at a susceptible
vertex is free. -/
private theorem mem_of_extInv {σ : Matching d} {s : ExtState d} (hs : ExtInv σ s) {h : HalfEdge d}
    (hx : s.1 (σ.1 h).1 = 0) : h ∈ s.2.1 := by
  obtain ⟨hsus, hτ, hag⟩ := hs
  have hσh := hsus _ hx
  have hτσ : s.2.2 (σ.1 h) = h := by rw [hag _ hσh]; exact (σ.2 h).2
  rw [← hτσ]
  exact ((mem_matchingsOn.mp hτ).1 _ hσh).1

/-- **The state-changing rates of the extended chain are the quenched rates.** Under the
invariant, for every vertex-state `y ≠ x` the events of the extended chain that lead to vertex
states `y` have total rate `jumpRate (mult σ) β ρ x y`. -/
private theorem sum_extRate_eq {σ : Matching d} {s : ExtState d} (hs : ExtInv σ s)
    {y : Fin n → Fin 3} (hy : y ≠ s.1) :
    ∑ e, (if (extSucc e s).1 = y then extRate β ρ e s else 0) = jumpRate (mult σ) β ρ s.1 y := by
  rw [Fintype.sum_sum_type]
  unfold jumpRate
  rw [sum_add_distrib]
  congr 1
  · -- infections
    simp_rw [sum_mult_eq σ s.1, mul_sum, mul_ite, mul_one, mul_zero]
    rw [show (∑ i, if s.1 i = 0 ∧ y = Function.update s.1 i 1 then
          ∑ h : HalfEdge d, (if s.1 h.1 = 1 ∧ (σ.1 h).1 = i then β else 0) else 0) =
        ∑ i, ∑ h : HalfEdge d, (if s.1 i = 0 ∧ y = Function.update s.1 i 1 ∧ s.1 h.1 = 1 ∧
          (σ.1 h).1 = i then β else 0) from
      sum_congr rfl fun i _ => by
        by_cases hc : s.1 i = 0 ∧ y = Function.update s.1 i 1
        · simp only [hc, and_self, true_and, ite_true]
        · simp only [hc, ite_false]
          exact (sum_eq_zero fun h _ => by
            simp only [ite_eq_right_iff]; exact fun hh => absurd ⟨hh.1, hh.2.1⟩ hc).symm,
      sum_comm]
    refine sum_congr rfl fun h _ => ?_
    symm
    simp only [extSucc, extRate]
    by_cases hF : h ∈ s.2.1 ∧ s.1 h.1 = 1
    · have hτ : s.2.2 h = σ.1 h := hs.2.2 h hF.1
      simp only [hF, and_self, ite_true, hτ]
      unfold infectAt
      by_cases h0 : s.1 (σ.1 h).1 = 0
      · simp only [h0, ite_true]
        by_cases hyu : y = Function.update s.1 (σ.1 h).1 1
        · rw [sum_eq_single (σ.1 h).1 (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
          simp [h0, hyu]
        · have hyu' : Function.update s.1 (σ.1 h).1 1 ≠ y := fun e => hyu e.symm
          simp only [hyu', ite_false]
          refine sum_eq_zero fun i _ => ?_
          simp only [ite_eq_right_iff]
          rintro ⟨-, hy', -, rfl⟩
          exact absurd hy' hyu
      · have hxy : s.1 ≠ y := Ne.symm hy
        simp only [h0, ite_false, hxy]
        refine sum_eq_zero fun i _ => ?_
        simp only [ite_eq_right_iff]
        rintro ⟨hi, -, -, rfl⟩
        exact absurd hi h0
    · simp only [hF, ite_false, ite_self]
      refine sum_eq_zero fun i _ => ?_
      simp only [ite_eq_right_iff]
      rintro ⟨hi, -, h1, rfl⟩
      exact absurd ⟨mem_of_extInv hs hi, h1⟩ hF
  · -- recoveries
    refine sum_congr rfl fun j _ => ?_
    simp only [extSucc, extRate]
    by_cases h1 : s.1 j = 1
    · by_cases h2 : y = Function.update s.1 j 2
      · subst h2; simp [h1]
      · have h2' : Function.update s.1 j 2 ≠ y := fun e => h2 e.symm
        simp [h1, h2, h2']
    · simp [h1]

/-! ### The final vertex states have the quenched law -/

section Final

variable {M : Fin n → Fin n → ℕ}

private theorem ctmcJumpPMF_eq_pure {hQ : IsRateMatrix (sirRateMatrix M β ρ)} {x : Fin n → Fin 3}
    (h0 : sirRateMatrix M β ρ x x = 0) : hQ.ctmcJumpPMF x = PMF.pure x := by
  ext y
  simp only [IsRateMatrix.ctmcJumpPMF, PMF.ofFintype_apply, ctmcJumpMatrix, h0, ite_true,
    PMF.pure_apply]
  by_cases hxy : y = x
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

private theorem sirPotential_lt_of_mem_support {hQ : IsRateMatrix (sirRateMatrix M β ρ)}
    {x y : Fin n → Fin 3} (h0 : sirRateMatrix M β ρ x x ≠ 0) (hy : y ∈ (hQ.ctmcJumpPMF x).support) :
    sirPotential y < sirPotential x := by
  have hJ : ctmcJumpMatrix (sirRateMatrix M β ρ) x y ≠ 0 := by
    intro h
    rw [PMF.mem_support_iff] at hy
    exact hy (by simp [IsRateMatrix.ctmcJumpPMF, h])
  rcases sir_step_cases hJ with ⟨habs, -⟩ | ⟨-, hstep⟩
  · exact absurd habs h0
  · have := (sir_real_step hstep).1; omega

theorem ctmcJumpPMF_isGraded (hQ : IsRateMatrix (sirRateMatrix M β ρ)) :
    IsGraded hQ.ctmcJumpPMF sirPotential := by
  intro x
  by_cases h0 : sirRateMatrix M β ρ x x = 0
  · exact Or.inl (ctmcJumpPMF_eq_pure h0)
  · exact Or.inr fun y hy => sirPotential_lt_of_mem_support h0 hy

end Final

theorem extGrade_extSucc_lt {s : ExtState d} {e : ExtEvent d} (he : extRate β ρ e s ≠ 0) :
    extGrade (extSucc e s) < extGrade s := by
  rcases e with h | j
  · have hh : h ∈ s.2.1 ∧ s.1 h.1 = 1 := by
      by_contra hc; exact he (by simp [extRate, hc])
    have hcard : (erase₂ s.2.1 h (s.2.2 h)).card < s.2.1.card := by
      calc (erase₂ s.2.1 h (s.2.2 h)).card ≤ (s.2.1.erase h).card := card_erase_le
        _ < s.2.1.card := card_erase_lt_of_mem hh.1
    have := sirPotential_infectAt_le s.1 (s.2.2 h).1
    simp only [extGrade, extSucc]
    omega
  · have hj : s.1 j = 1 := by
      by_contra hc; exact he (by simp [extRate, hc])
    have := sirPotential_update_two hj
    simp only [extGrade, extSucc]
    omega

-- **The extended chain ends where the quenched chain ends.** For a matching `σ` and an
-- extended state satisfying the invariant, the final vertex states of the extended chain have the
-- law of the final state of the quenched jump chain on the multigraph of `σ`.
theorem map_absorbLaw_extKernel (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (σ : Matching d)
    (hQ : IsRateMatrix (sirRateMatrix (mult σ) β ρ)) (s : ExtState d) (hs : ExtInv σ s) :
    (absorbLaw (extKernel hβ hρ) extGrade s).map Prod.fst =
      absorbLaw hQ.ctmcJumpPMF sirPotential s.1 := by
  induction hN : extGrade s using Nat.strong_induction_on generalizing s with
  | _ N ih =>
  set Q := sirRateMatrix (mult σ) β ρ with hQdef
  set x := s.1 with hx
  set Fq := absorbLaw hQ.ctmcJumpPMF sirPotential with hFq
  have hKq := ctmcJumpPMF_isGraded (β := β) (ρ := ρ) hQ
  have hKe := extKernel_isGraded (d := d) hβ hρ
  -- the rates of the events leading to each `y ≠ x` are the quenched rates
  have hF1 : ∀ y, y ≠ x → ∑ e, (if (extSucc e s).1 = y then extRate β ρ e s else 0) = Q x y := by
    intro y hy
    rw [sum_extRate_eq hs hy]
    change jumpRate (mult σ) β ρ x y = sirRateMatrix (mult σ) β ρ x y
    simp [sirRateMatrix, hy]
  have hrow : ∑ y ∈ univ.erase x, Q x y = -Q x x := by
    have := hQ.sum_row x
    rw [← add_sum_erase _ _ (mem_univ x)] at this
    linarith
  have hQnn : ∀ y ∈ univ.erase x, 0 ≤ Q x y := fun y hy => hQ.nonneg_of_ne (ne_of_mem_erase hy).symm
  have hr_nn := extRate_nonneg (d := d) hβ hρ
  by_cases hW : totalRate (extRate β ρ) s = 0
  · -- absorbing for the extended chain, hence for the quenched chain
    have hpure : extKernel hβ hρ s = PMF.pure s := jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ hW
    have hr0 : ∀ e, extRate β ρ e s = 0 := fun e =>
      (sum_eq_zero_iff_of_nonneg fun e _ => hr_nn e s).mp hW e (mem_univ e)
    have hQ0 : ∀ y ∈ univ.erase x, Q x y = 0 := fun y hy => by
      rw [← hF1 y (ne_of_mem_erase hy)]; simp [hr0]
    have hxx : Q x x = 0 := by rw [← neg_eq_zero, ← hrow]; exact sum_eq_zero hQ0
    rw [absorbLaw_of_pure hpure, PMF.pure_map, hFq, absorbLaw_of_pure (ctmcJumpPMF_eq_pure hxx)]
  · have hlt : ∀ s' ∈ (extKernel hβ hρ s).support, extGrade s' < extGrade s := by
      intro s' hs'
      obtain ⟨e, he, rfl⟩ := mem_support_jumpPMF hW hs'
      exact extGrade_extSucc_lt he
    set ev := eventPMF (extRate β ρ) (extRate_nonneg hβ hρ) s hW with hev
    have hK : extKernel hβ hρ s = ev.map fun e => extSucc e s := by
      simp only [extKernel, jumpPMF, dite_eq_right hW, hev]
    have hstep : (absorbLaw (extKernel hβ hρ) extGrade s).map Prod.fst =
        ev.bind fun e => Fq (extSucc e s).1 := by
      rw [absorbLaw_of_lt hKe hlt, hK, PMF.bind_map, PMF.map_bind]
      refine bind_congr_support _ fun e he => ?_
      have hre : extRate β ρ e s ≠ 0 := by
        intro h0
        rw [PMF.mem_support_iff] at he
        exact he (by simp [hev, eventPMF, h0])
      exact ih _ (hN ▸ extGrade_extSucc_lt hre) _ (extInv_extSucc hs hre) rfl
    rw [hstep]
    by_cases hq : Q x x = 0
    · -- the quenched chain is absorbed: every positive-rate event is silent
      have hQ0 : ∀ y ∈ univ.erase x, Q x y = 0 := fun y hy =>
        (sum_eq_zero_iff_of_nonneg hQnn).mp (by rw [hrow, hq, neg_zero]) y hy
      have hsilent : ∀ e ∈ ev.support, (extSucc e s).1 = x := by
        intro e he
        by_contra hne
        have hre : extRate β ρ e s ≠ 0 := by
          intro h0
          rw [PMF.mem_support_iff] at he
          exact he (by simp [hev, eventPMF, h0])
        have hpos : 0 < extRate β ρ e s := lt_of_le_of_ne (hr_nn e s) (Ne.symm hre)
        have hle : extRate β ρ e s ≤
            ∑ e', (if (extSucc e' s).1 = (extSucc e s).1 then extRate β ρ e' s else 0) := by
          refine le_trans (le_of_eq (ite_eq_left rfl).symm) (single_le_sum (f := fun e' =>
            if (extSucc e' s).1 = (extSucc e s).1 then extRate β ρ e' s else 0)
            (fun e' _ => by split_ifs <;> simp [hr_nn e' s]) (mem_univ e))
        rw [hF1 _ hne, hQ0 _ (mem_erase.mpr ⟨hne, mem_univ _⟩)] at hle
        linarith
      rw [bind_congr_support ev fun e he => by rw [hsilent e he], PMF.bind_const]
    · -- compare the two first-step decompositions
      have hqpos : 0 < -Q x x := by
        have : Q x x ≤ 0 := hQ.diag_nonpos x
        exact lt_of_le_of_ne (by linarith) (by intro h; apply hq; linarith)
      have hrec : Fq x = (hQ.ctmcJumpPMF x).bind Fq :=
        absorbLaw_of_lt hKq fun y hy => sirPotential_lt_of_mem_support hq hy
      rw [hrec]
      ext z
      set f : (Fin n → Fin 3) → ℝ := fun y => (Fq y z).toReal with hf
      have hfin : ∀ y, Fq y z ≠ ∞ := fun y => PMF.apply_ne_top _ _
      have hWpos : 0 < totalRate (extRate β ρ) s :=
        lt_of_le_of_ne (sum_nonneg fun e _ => hr_nn e s) (Ne.symm hW)
      set Wt := totalRate (extRate β ρ) s with hWt
      -- both sides as real sums
      have hL : (ev.bind fun e => Fq (extSucc e s).1) z =
          ENNReal.ofReal (∑ e, extRate β ρ e s / Wt * f (extSucc e s).1) := by
        rw [PMF.bind_apply, tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun e _ =>
          mul_nonneg (div_nonneg (hr_nn e s) hWpos.le) ENNReal.toReal_nonneg)]
        refine sum_congr rfl fun e _ => ?_
        rw [ENNReal.ofReal_mul (div_nonneg (hr_nn e s) hWpos.le), ENNReal.ofReal_toReal (hfin _)]
        simp [hev, eventPMF, hWt]
      have hR : ((hQ.ctmcJumpPMF x).bind Fq) z =
          ENNReal.ofReal (∑ y, ctmcJumpMatrix Q x y * f y) := by
        rw [PMF.bind_apply, tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun y _ =>
          mul_nonneg (hQ.ctmcJumpMatrix_nonneg x y) ENNReal.toReal_nonneg)]
        refine sum_congr rfl fun y _ => ?_
        rw [ENNReal.ofReal_mul (hQ.ctmcJumpMatrix_nonneg x y), ENNReal.ofReal_toReal (hfin _)]
        simp [IsRateMatrix.ctmcJumpPMF]
      -- `f x` is the quenched first-step average
      have hfx : f x = ∑ y, ctmcJumpMatrix Q x y * f y := by
        have h1 : Fq x z = ((hQ.ctmcJumpPMF x).bind Fq) z := by rw [← hrec]
        rw [hR] at h1
        rw [hf]
        dsimp only
        rw [h1, ENNReal.toReal_ofReal (sum_nonneg fun y _ =>
          mul_nonneg (hQ.ctmcJumpMatrix_nonneg x y) ENNReal.toReal_nonneg)]
      have hJM : ∀ y, ctmcJumpMatrix Q x y = if y = x then 0 else Q x y / -Q x x := by
        intro y
        simp only [ctmcJumpMatrix, hq, ite_false]
        by_cases hy : y = x
        · simp [hy]
        · simp [hy, Ne.symm hy]
      set A := ∑ y ∈ univ.erase x, Q x y * f y with hA
      have hRval : ∑ y, ctmcJumpMatrix Q x y * f y = A / -Q x x := by
        rw [← add_sum_erase _ _ (mem_univ x), hJM x, ite_eq_left rfl, zero_mul, zero_add, hA,
          sum_div]
        refine sum_congr rfl fun y hy => ?_
        rw [hJM y, ite_eq_right (ne_of_mem_erase hy)]
        ring
      -- regroup the events by the vertex states they lead to
      have hgroup : ∑ e, extRate β ρ e s / Wt * f (extSucc e s).1 =
          ∑ y, (∑ e, (if (extSucc e s).1 = y then extRate β ρ e s else 0)) / Wt * f y := by
        rw [← sum_fiberwise univ (fun e => (extSucc e s).1)]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_div, sum_mul, sum_filter]
        refine sum_congr rfl fun e _ => ?_
        split_ifs with hey
        · rw [hey]
        · simp
      have hself : ∑ e, (if (extSucc e s).1 = x then extRate β ρ e s else 0) = Wt - -Q x x := by
        have htot : Wt = ∑ y, ∑ e, (if (extSucc e s).1 = y then extRate β ρ e s else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun e _ => ?_
          rw [sum_ite_eq]
          simp
        rw [htot, ← add_sum_erase _ _ (mem_univ x), sum_congr rfl fun y hy => hF1 y
          (ne_of_mem_erase hy), hrow]
        ring
      have hLval : ∑ e, extRate β ρ e s / Wt * f (extSucc e s).1 = A / -Q x x := by
        rw [hgroup, ← add_sum_erase _ _ (mem_univ x), hself,
          sum_congr rfl fun y hy => by rw [hF1 y (ne_of_mem_erase hy)], hfx, hRval]
        rw [show ∑ y ∈ univ.erase x, Q x y / Wt * f y = A / Wt by
          rw [hA, sum_div]; exact sum_congr rfl fun y _ => by ring]
        field_simp
        ring
      rw [hL, hR, hLval, hRval]

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
