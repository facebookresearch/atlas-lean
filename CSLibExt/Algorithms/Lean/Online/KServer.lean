/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Algorithms.Lean.Online.CompetitiveFramework
import Mathlib.Tactic

@[expose] public section

/-!
The k-server problem on a finite rational metric (Borodin–El-Yaniv,
Online Computation and Competitive Analysis, 1998, ch. 10).

Configurations are ordered k-tuples `Fin k → P`.

## Cost model

The cost charged between consecutive configurations is the
minimum-weight matching distance `matchDist`; requests before the
first answer start from the initial configuration `C₀`. The offline
optimum is the framework infimum `optCost`.

`workFn` and `wfStep` define the work function `w_t`; this file proves
`OPT ≥ min w_t`, while the Lipschitz lemma and attainment are deferred
to later stages.

References: Borodin–El-Yaniv 1998; Koutsoupias–Papadimitriou 1995.
-/

namespace Cslib.Algorithms.Lean.Online.KServer

open CompetitiveFramework

/-- A finite metric with rational distances, given explicitly. -/
structure RatMetric (P : Type*) where
  d : P → P → ℚ
  d_self : ∀ x, d x x = 0
  d_comm : ∀ x y, d x y = d y x
  d_triangle : ∀ x y z, d x z ≤ d x y + d y z
  eq_of_d_eq_zero : ∀ {x y}, d x y = 0 → x = y

namespace RatMetric

variable {P : Type*} {k : ℕ} (M : RatMetric P)

theorem d_nonneg (x y : P) : 0 ≤ M.d x y := by
  have h := M.d_triangle x y x
  rw [M.d_self, M.d_comm y x] at h
  linarith

/-- Minimum-weight matching distance between configurations. -/
def matchDist (A B : Fin k → P) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty fun π : Equiv.Perm (Fin k) => ∑ i, M.d (A i) (B (π i))

theorem matchDist_le (A B : Fin k → P) (π : Equiv.Perm (Fin k)) :
    matchDist M A B ≤ ∑ i, M.d (A i) (B (π i)) := by
  unfold matchDist
  exact Finset.inf'_le _ (Finset.mem_univ π)

theorem matchDist_nonneg (A B : Fin k → P) : 0 ≤ matchDist M A B := by
  unfold matchDist
  apply Finset.le_inf'
  intro π _
  apply Finset.sum_nonneg
  intro i _
  exact M.d_nonneg _ _

theorem matchDist_self (A : Fin k → P) : matchDist M A A = 0 := by
  apply le_antisymm
  · have h := M.matchDist_le A A 1
    simpa [M.d_self] using h
  · exact M.matchDist_nonneg _ _

/-- Total matching cost of a trace from a starting configuration. -/
def traceCost : (Fin k → P) → List (P × (Fin k → P)) → ℚ
  | _, [] => 0
  | C, (_, C') :: τ => matchDist M C C' + traceCost C' τ

theorem traceCost_nonneg : ∀ (C : Fin k → P) (τ : List (P × (Fin k → P))),
    0 ≤ traceCost M C τ := by
  intro C τ
  induction τ generalizing C with
  | nil => simp [traceCost]
  | cons hd tl ih =>
    cases hd with
    | mk _ C' =>
      simp only [traceCost]
      have h1 := M.matchDist_nonneg C C'
      have h2 := ih C'
      linarith

/-- The k-server online problem from initial configuration `C₀`. -/
def kServer [NeZero k] (C₀ : Fin k → P) : OnlineProblem P (Fin k → P) where
  legal _ := True
  legal_nil := trivial
  legal_prefix h := trivial
  feasible τ := ∀ p ∈ τ, ∃ i, p.2 i = p.1
  feasible_nil := by simp
  feasible_prefix h := by
    intro p hp
    exact h p (List.mem_append_left _ hp)
  feasible_requests _ := trivial
  nonblocking := by
    intro τ r hτ _
    refine ⟨fun _ => r, ?_⟩
    intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    cases hp with
    | inl hp => exact hτ p hp
    | inr hp => exact ⟨0, by simp [hp]⟩
  cost τ := (traceCost M C₀ τ : ℝ)
  cost_nonneg τ := by
    exact_mod_cast traceCost_nonneg M C₀ τ

/-- One work-function update for request `r`. -/
def wfStep [Fintype P] [DecidableEq P] [NeZero k] (r : P)
    (w : (Fin k → P) → ℚ) (X : Fin k → P) : ℚ :=
  (Finset.univ.filter fun Y => ∃ i, Y i = r).inf' ⟨fun _ => r, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(0 : Fin k), trivial⟩⟩ fun Y => w Y + matchDist M Y X

/-- Work function after serving `σ` from `C₀`. -/
def workFn [Fintype P] [DecidableEq P] [NeZero k] (C₀ : Fin k → P) (σ : List P) : (Fin k → P) → ℚ :=
  σ.foldl (fun w r => wfStep M r w) (matchDist M C₀)

theorem workFn_nil [Fintype P] [DecidableEq P] [NeZero k] (C₀ : Fin k → P) :
    workFn M C₀ [] = matchDist M C₀ := by
  simp [workFn]

theorem workFn_append_singleton [Fintype P] [DecidableEq P] [NeZero k] (C₀ : Fin k → P)
    (σ : List P) (r : P) :
    workFn M C₀ (σ ++ [r]) = wfStep M r (workFn M C₀ σ) := by
  simp [workFn, List.foldl_append]

/-- The work-function step is below every covering candidate. -/
theorem wfStep_le_of_cover [Fintype P] [DecidableEq P] [NeZero k] (r : P)
    (w : (Fin k → P) → ℚ) (X Y : Fin k → P) (hY : ∃ i, Y i = r) :
    wfStep M r w X ≤ w Y + matchDist M Y X := by
  unfold wfStep
  apply Finset.inf'_le
  simpa using hY

/-- The last configuration of a trace, defaulting to its start. -/
def lastConfig : (Fin k → P) → List (P × (Fin k → P)) → Fin k → P
  | C, [] => C
  | _, (_, C') :: τ => lastConfig C' τ

/-- Every feasible trace bounds the work function from above. -/
theorem workFn_le_of_feasible [Fintype P] [DecidableEq P] [NeZero k] :
    ∀ (τ : List (P × (Fin k → P))), (∀ p ∈ τ, ∃ i, p.2 i = p.1) →
      ∀ (w : (Fin k → P) → ℚ) (C X : Fin k → P),
        (∀ C X, w X ≤ w C + matchDist M C X) →
        (τ.map Prod.fst).foldl (fun w r => wfStep M r w) w X
          ≤ w C + traceCost M C τ + matchDist M (lastConfig C τ) X := by
  have hTri : ∀ A B Cc : Fin k → P,
      matchDist M A Cc ≤ matchDist M A B + matchDist M B Cc := by
    intro A B Cc
    have hle : ∀ π₁ π₂ : Equiv.Perm (Fin k), matchDist M A Cc ≤
        (∑ i, M.d (A i) (B (π₁ i))) + (∑ i, M.d (B i) (Cc (π₂ i))) := by
      intro π₁ π₂
      have h1 := M.matchDist_le A Cc (π₁.trans π₂)
      simp only [Equiv.trans_apply] at h1
      have h2 : (∑ i, M.d (A i) (Cc (π₂ (π₁ i))))
          ≤ (∑ i, M.d (A i) (B (π₁ i))) + (∑ i, M.d (B i) (Cc (π₂ i))) := by
        have hpt : ∀ i, M.d (A i) (Cc (π₂ (π₁ i)))
            ≤ M.d (A i) (B (π₁ i)) + M.d (B (π₁ i)) (Cc (π₂ (π₁ i))) :=
          fun i => M.d_triangle _ _ _
        have hsum : (∑ i, M.d (A i) (Cc (π₂ (π₁ i))))
            ≤ (∑ i, (M.d (A i) (B (π₁ i))
              + M.d (B (π₁ i)) (Cc (π₂ (π₁ i))))) :=
          Finset.sum_le_sum (fun i _ => hpt i)
        rw [Finset.sum_add_distrib] at hsum
        have hre : (∑ i, M.d (B (π₁ i)) (Cc (π₂ (π₁ i))))
            = (∑ i, M.d (B i) (Cc (π₂ i))) :=
          Equiv.sum_comp π₁ (fun j => M.d (B j) (Cc (π₂ j)))
        rwa [hre] at hsum
      exact le_trans h1 h2
    have hcoll1 : ∀ π₁ : Equiv.Perm (Fin k), matchDist M A Cc ≤
        (∑ i, M.d (A i) (B (π₁ i))) + matchDist M B Cc := by
      intro π₁
      have hinf : matchDist M A Cc - (∑ i, M.d (A i) (B (π₁ i)))
          ≤ matchDist M B Cc := by
        apply Finset.le_inf'
        intro π₂ _
        have h := hle π₁ π₂
        linarith
      linarith
    have hcoll0 : matchDist M A Cc - matchDist M B Cc ≤ matchDist M A B := by
      apply Finset.le_inf'
      intro π₁ _
      have h := hcoll1 π₁
      linarith
    linarith
  have hPres : ∀ (r : P) (w : (Fin k → P) → ℚ),
      (∀ C X, w X ≤ w C + matchDist M C X) →
      ∀ C X, wfStep M r w X ≤ wfStep M r w C + matchDist M C X := by
    intro r w hLip C X
    have hmem : ∀ Y ∈ Finset.univ.filter (fun Y : Fin k → P => ∃ i, Y i = r),
        wfStep M r w X - matchDist M C X ≤ w Y + matchDist M Y C := by
      intro Y hYmem
      have hY : ∃ i, Y i = r := by
        simpa using hYmem
      have h1 := M.wfStep_le_of_cover r w X Y hY
      have h2 := hTri Y C X
      linarith
    have hinf : wfStep M r w X - matchDist M C X ≤ wfStep M r w C := by
      apply Finset.le_inf'
      intro Y hY
      exact hmem Y hY
    linarith
  intro τ
  induction τ with
  | nil =>
    intro hfeas w C X hLip
    simp only [List.map_nil, List.foldl_nil, traceCost, lastConfig]
    have h := hLip C X
    linarith
  | cons hd tl ih =>
    intro hfeas w C X hLip
    obtain ⟨r, D⟩ := hd
    have hD : ∃ i, D i = r := hfeas (r, D) (by simp)
    have htl : ∀ p ∈ tl, ∃ i, p.2 i = p.1 := fun p hp => hfeas p (by simp [hp])
    simp only [List.map_cons, List.foldl_cons, traceCost, lastConfig]
    have hih := ih htl (wfStep M r w) D X (hPres r w hLip)
    have hstep := M.wfStep_le_of_cover r w D D hD
    have hDD := M.matchDist_self D
    have hLipD := hLip C D
    linarith

/-- The framework optimum is at least the minimum work-function value. -/
theorem ofReal_min_workFn_le_optCost [Fintype P] [DecidableEq P] [NeZero k] (C₀ : Fin k → P)
    (σ : List P) :
    ENNReal.ofReal ↑(Finset.univ.inf' ⟨C₀, Finset.mem_univ C₀⟩ (workFn M C₀ σ))
      ≤ optCost (kServer M C₀) σ := by
  have hTri : ∀ A B Cc : Fin k → P,
      matchDist M A Cc ≤ matchDist M A B + matchDist M B Cc := by
    intro A B Cc
    have hle : ∀ π₁ π₂ : Equiv.Perm (Fin k), matchDist M A Cc ≤
        (∑ i, M.d (A i) (B (π₁ i))) + (∑ i, M.d (B i) (Cc (π₂ i))) := by
      intro π₁ π₂
      have h1 := M.matchDist_le A Cc (π₁.trans π₂)
      simp only [Equiv.trans_apply] at h1
      have h2 : (∑ i, M.d (A i) (Cc (π₂ (π₁ i))))
          ≤ (∑ i, M.d (A i) (B (π₁ i))) + (∑ i, M.d (B i) (Cc (π₂ i))) := by
        have hpt : ∀ i, M.d (A i) (Cc (π₂ (π₁ i)))
            ≤ M.d (A i) (B (π₁ i)) + M.d (B (π₁ i)) (Cc (π₂ (π₁ i))) :=
          fun i => M.d_triangle _ _ _
        have hsum : (∑ i, M.d (A i) (Cc (π₂ (π₁ i))))
            ≤ (∑ i, (M.d (A i) (B (π₁ i))
              + M.d (B (π₁ i)) (Cc (π₂ (π₁ i))))) :=
          Finset.sum_le_sum (fun i _ => hpt i)
        rw [Finset.sum_add_distrib] at hsum
        have hre : (∑ i, M.d (B (π₁ i)) (Cc (π₂ (π₁ i))))
            = (∑ i, M.d (B i) (Cc (π₂ i))) :=
          Equiv.sum_comp π₁ (fun j => M.d (B j) (Cc (π₂ j)))
        rwa [hre] at hsum
      exact le_trans h1 h2
    have hcoll1 : ∀ π₁ : Equiv.Perm (Fin k), matchDist M A Cc ≤
        (∑ i, M.d (A i) (B (π₁ i))) + matchDist M B Cc := by
      intro π₁
      have hinf : matchDist M A Cc - (∑ i, M.d (A i) (B (π₁ i)))
          ≤ matchDist M B Cc := by
        apply Finset.le_inf'
        intro π₂ _
        have h := hle π₁ π₂
        linarith
      linarith
    have hcoll0 : matchDist M A Cc - matchDist M B Cc ≤ matchDist M A B := by
      apply Finset.le_inf'
      intro π₁ _
      have h := hcoll1 π₁
      linarith
    linarith
  have hLip0 : ∀ C X : Fin k → P,
      matchDist M C₀ X ≤ matchDist M C₀ C + matchDist M C X :=
    fun C X => hTri C₀ C X
  unfold optCost
  apply le_iInf₂
  intro τ hτ
  obtain ⟨hfeas', hmap⟩ := hτ
  have hfeas : ∀ p ∈ τ, ∃ i, p.2 i = p.1 := hfeas'
  have hcost : (kServer M C₀).cost τ = ↑(traceCost M C₀ τ) := rfl
  rw [hcost]
  apply ENNReal.ofReal_le_ofReal
  rw [← hmap]
  have hmin : Finset.univ.inf' ⟨C₀, Finset.mem_univ C₀⟩ (workFn M C₀ (τ.map Prod.fst))
      ≤ workFn M C₀ (τ.map Prod.fst) (lastConfig C₀ τ) :=
    Finset.inf'_le _ (Finset.mem_univ _)
  have hwork : workFn M C₀ (τ.map Prod.fst) (lastConfig C₀ τ)
      ≤ matchDist M C₀ C₀ + traceCost M C₀ τ
        + matchDist M (lastConfig C₀ τ) (lastConfig C₀ τ) :=
    workFn_le_of_feasible M τ hfeas (matchDist M C₀) C₀ (lastConfig C₀ τ) hLip0
  have h00 : matchDist M C₀ C₀ = 0 := M.matchDist_self C₀
  have hlast : matchDist M (lastConfig C₀ τ) (lastConfig C₀ τ) = 0 :=
    M.matchDist_self _
  have h1 : Finset.univ.inf' ⟨C₀, Finset.mem_univ C₀⟩ (workFn M C₀ (τ.map Prod.fst))
      ≤ traceCost M C₀ τ := by
    rw [h00, hlast] at hwork
    linarith
  exact_mod_cast h1

end RatMetric

end Cslib.Algorithms.Lean.Online.KServer
