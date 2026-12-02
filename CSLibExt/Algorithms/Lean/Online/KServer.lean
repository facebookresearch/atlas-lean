/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Algorithms.Lean.Online.CompetitiveFramework
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Tactic

@[expose] public section

/-!
The k-server problem on a metric space (Borodin–El-Yaniv, Online Computation
and Competitive Analysis, 1998, ch. 10).

The points form a metric space `P` (`[MetricSpace P]`, with real distances
`dist`), which need not be finite. Configurations of `k` servers are ordered
k-tuples `Fin k → P`, and the problem `kServer` needs `k ≥ 1` (`[NeZero k]`).
`UniformFin m` is the type of the points `Fin m` with the uniform metric, in
which every two distinct points are at distance 1.

## Cost model

The cost charged between consecutive configurations is the
minimum-weight matching distance `matchDist`, the least total distance
over all relabellings of the servers; the first answer is charged from
the initial configuration `C₀`. The offline optimum is the framework
infimum `optCost`.

## Work functions

The work-function step `wfStep`, the work function `workFn` and the work
function algorithm `wfa` take minima over configurations with a server at
the current request, so they assume a finite point type (`[Fintype P]`,
`[DecidableEq P]`) and `k ≥ 1`. Under these assumptions this file proves that the offline
optimum on each request list equals the minimum work value
(`optCost_eq_ofReal_min_workFn`), that some feasible trace attains it
(`exists_feasible_trace_attains_optCost`), and that the work function is
1-Lipschitz in the matching distance (`abs_workFn_sub_le_matchDist`).
The work function algorithm is defined as a state machine; its
`(2k-1)`-competitiveness in general is not claimed. With one server, on any
metric space, every feasible strategy is optimal (`optCost_eq_algCost_one`), so
the work function algorithm is too (`optCost_eq_algCost_wfa_one`); this says
nothing about its choice rule.

References: Borodin–El-Yaniv 1998; E. Koutsoupias and C. H. Papadimitriou,
*On the k-server conjecture*, J. ACM 42(5), 1995.
-/

namespace Cslib.Algorithms.Lean.Online.KServer

open CompetitiveFramework

/-- The points `Fin m` with the uniform metric, in which every two distinct
points are at distance 1. It is a type of its own, so that this metric is
chosen explicitly. -/
def UniformFin (m : ℕ) : Type := Fin m

namespace UniformFin

variable {m : ℕ}

instance : DecidableEq (UniformFin m) := inferInstanceAs (DecidableEq (Fin m))

instance : Fintype (UniformFin m) := inferInstanceAs (Fintype (Fin m))

instance [NeZero m] : Inhabited (UniformFin m) := inferInstanceAs (Inhabited (Fin m))

instance [NeZero m] {i : ℕ} : OfNat (UniformFin m) i := inferInstanceAs (OfNat (Fin m) i)

/-- The uniform metric on `UniformFin m`: distance 0 between equal points and 1
between distinct points. -/
noncomputable instance : MetricSpace (UniformFin m) where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by
    obtain h | h := eq_or_ne x y
    · simp [h]
    · simp [h, h.symm]
  dist_triangle x y z := by
    by_cases x = y <;> by_cases x = z <;> by_cases y = z <;> simp_all
  eq_of_dist_eq_zero := by simp

/-- In `UniformFin m`, the distance is 0 between equal points and 1 between
distinct points. -/
theorem dist_eq (x y : UniformFin m) : dist x y = if x = y then 0 else 1 := rfl

end UniformFin

variable {P : Type*} [MetricSpace P] {k : ℕ}

/-- The matching distance between two configurations `A B : Fin k → P` of `k`
servers in a metric space `P`: the minimum over all permutations `π` of `Fin k`
of `∑ i, dist (A i) (B (π i))`, so servers may be relabelled. -/
noncomputable def matchDist (A B : Fin k → P) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun π : Equiv.Perm (Fin k) => ∑ i, dist (A i) (B (π i))

/-- The matching distance is at most the total distance under any fixed
permutation `π` of the servers. -/
theorem matchDist_le (A B : Fin k → P) (π : Equiv.Perm (Fin k)) :
    matchDist A B ≤ ∑ i, dist (A i) (B (π i)) := by
  unfold matchDist
  exact Finset.inf'_le _ (Finset.mem_univ π)

/-- The matching distance is nonnegative. -/
theorem matchDist_nonneg (A B : Fin k → P) : 0 ≤ matchDist A B := by
  unfold matchDist
  apply Finset.le_inf'
  intro π _
  apply Finset.sum_nonneg
  intro i _
  exact dist_nonneg

/-- The matching distance from a configuration to itself is zero. -/
theorem matchDist_self (A : Fin k → P) : matchDist A A = 0 := by
  apply le_antisymm
  · have h := matchDist_le A A 1
    simpa [dist_self] using h
  · exact matchDist_nonneg _ _

/-- The matching distance is symmetric. -/
theorem matchDist_comm (A B : Fin k → P) : matchDist A B = matchDist B A := by
  have hle : ∀ A B : Fin k → P, matchDist A B ≤ matchDist B A := by
    intro A B
    unfold matchDist
    apply Finset.le_inf'
    intro π _
    have h := matchDist_le A B π.symm
    have hre : (∑ i, dist (B i) (A (π i))) = ∑ i, dist (A i) (B (π.symm i)) := by
      have h1 := Equiv.sum_comp π.symm (fun j => dist (B j) (A (π j)))
      simp only [Equiv.apply_symm_apply] at h1
      have h2 : (∑ i, dist (B (π.symm i)) (A i))
          = ∑ i, dist (A i) (B (π.symm i)) :=
        Finset.sum_congr rfl (fun i _ => dist_comm _ _)
      rw [h2] at h1
      exact h1.symm
    rw [hre]
    exact h
  exact le_antisymm (hle A B) (hle B A)

/-- The matching distance satisfies the triangle inequality:
`matchDist A C ≤ matchDist A B + matchDist B C`. -/
theorem matchDist_triangle (A B C : Fin k → P) :
    matchDist A C ≤ matchDist A B + matchDist B C := by
  obtain ⟨π₁, _, h1⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun π : Equiv.Perm (Fin k) => ∑ i, dist (A i) (B (π i)))
  obtain ⟨π₂, _, h2⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun π : Equiv.Perm (Fin k) => ∑ i, dist (B i) (C (π i)))
  have e1 : matchDist A B = ∑ i, dist (A i) (B (π₁ i)) := by
    unfold matchDist
    exact h1
  have e2 : matchDist B C = ∑ i, dist (B i) (C (π₂ i)) := by
    unfold matchDist
    exact h2
  have hle := matchDist_le A C (π₁.trans π₂)
  simp only [Equiv.trans_apply] at hle
  have hpt : ∀ i, dist (A i) (C (π₂ (π₁ i)))
      ≤ dist (A i) (B (π₁ i)) + dist (B (π₁ i)) (C (π₂ (π₁ i))) :=
    fun i => dist_triangle _ _ _
  have hsum : (∑ i, dist (A i) (C (π₂ (π₁ i))))
      ≤ (∑ i, (dist (A i) (B (π₁ i))
        + dist (B (π₁ i)) (C (π₂ (π₁ i))))) :=
    Finset.sum_le_sum (fun i _ => hpt i)
  rw [Finset.sum_add_distrib] at hsum
  have hre : (∑ i, dist (B (π₁ i)) (C (π₂ (π₁ i))))
      = (∑ i, dist (B i) (C (π₂ i))) :=
    Equiv.sum_comp π₁ (fun j => dist (B j) (C (π₂ j)))
  rw [hre, ← e1, ← e2] at hsum
  exact le_trans hle hsum

/-- The cost of a trace of (request, configuration) pairs in a metric space
from a starting configuration `C`: the sum of the matching distances between consecutive
configurations, starting with `C` and the first configuration of the trace;
the requests are ignored. -/
noncomputable def traceCost : (Fin k → P) → List (P × (Fin k → P)) → ℝ
  | _, [] => 0
  | C, (_, C') :: τ => matchDist C C' + traceCost C' τ

/-- The cost of a trace is nonnegative. -/
theorem traceCost_nonneg : ∀ (C : Fin k → P) (τ : List (P × (Fin k → P))),
    0 ≤ traceCost C τ := by
  intro C τ
  induction τ generalizing C with
  | nil => simp [traceCost]
  | cons hd tl ih =>
    cases hd with
    | mk _ C' =>
      simp only [traceCost]
      have h1 := matchDist_nonneg C C'
      have h2 := ih C'
      linarith

/-- The k-server online problem with `k ≥ 1` servers starting in configuration
`C₀`: every request list is legal, a trace is feasible when each answered
configuration has a server at its request, and a trace costs `traceCost` from
`C₀`. The point type is any metric space and need not be finite. -/
noncomputable def kServer [NeZero k] (C₀ : Fin k → P) : OnlineProblem P (Fin k → P) where
  legal _ := True
  legal_nil := trivial
  legal_prefix _h := trivial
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
  cost τ := (traceCost C₀ τ : ℝ)
  cost_nonneg τ := by
    exact traceCost_nonneg C₀ τ

/-- One work-function update for request `r` on a finite point type with
`k ≥ 1`: the new value at `X` is the minimum, over configurations `Y` with a
server at `r`, of `w Y + matchDist Y X`. -/
noncomputable def wfStep [Fintype P] [DecidableEq P] [NeZero k] (r : P)
    (w : (Fin k → P) → ℝ) (X : Fin k → P) : ℝ :=
  (Finset.univ.filter fun Y => ∃ i, Y i = r).inf' ⟨fun _ => r, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(0 : Fin k), trivial⟩⟩ fun Y => w Y + matchDist Y X

/-- The work function after serving the request list `σ` from `C₀`, on a
finite point type with `k ≥ 1`: start from `matchDist C₀` and apply `wfStep`
for each request of `σ` in order. -/
noncomputable def workFn [Fintype P] [DecidableEq P] [NeZero k] (C₀ : Fin k → P)
    (σ : List P) : (Fin k → P) → ℝ :=
  σ.foldl (fun w r => wfStep r w) (matchDist C₀)

/-- On a finite point type with `k ≥ 1`, before any request the work function is
the matching distance from `C₀`. -/
theorem workFn_nil [Fintype P] [DecidableEq P] [NeZero k] (C₀ : Fin k → P) :
    workFn C₀ [] = matchDist C₀ := by
  simp [workFn]

/-- On a finite point type with `k ≥ 1`, appending one request `r` to the request
list applies one work-function step for `r` to the work function. -/
theorem workFn_append_singleton [Fintype P] [DecidableEq P] [NeZero k] (C₀ : Fin k → P)
    (σ : List P) (r : P) :
    workFn C₀ (σ ++ [r]) = wfStep r (workFn C₀ σ) := by
  simp [workFn, List.foldl_append]

/-- On a finite point type with `k ≥ 1`, for any configuration `Y` with a server
at `r`, the work-function step for `r` at `X` is at most `w Y + matchDist Y X`. -/
theorem wfStep_le_of_cover [Fintype P] [DecidableEq P] [NeZero k] (r : P)
    (w : (Fin k → P) → ℝ) (X Y : Fin k → P) (hY : ∃ i, Y i = r) :
    wfStep r w X ≤ w Y + matchDist Y X := by
  unfold wfStep
  apply Finset.inf'_le
  simpa using hY

omit [MetricSpace P] in
/-- The last configuration of a trace started from `C`; it is `C` for the empty
trace. -/
def lastConfig : (Fin k → P) → List (P × (Fin k → P)) → Fin k → P
  | C, [] => C
  | _, (_, C') :: τ => lastConfig C' τ

/-- The cost of a trace from `C` is at least the matching distance from `C` to the
trace's last configuration: a schedule from `C` that ends in `X` costs at least
`matchDist C X`. -/
theorem matchDist_lastConfig_le_traceCost :
    ∀ (C : Fin k → P) (τ : List (P × (Fin k → P))),
      matchDist C (lastConfig C τ) ≤ traceCost C τ
  | C, [] => by simp [lastConfig, traceCost, matchDist_self]
  | C, (_, C') :: τ => by
    simp only [lastConfig, traceCost]
    have h1 := matchDist_triangle C C' (lastConfig C' τ)
    have h2 := matchDist_lastConfig_le_traceCost C' τ
    linarith

/-- On a finite point type with `k ≥ 1`, let `w` be 1-Lipschitz in the matching
distance (`w X ≤ w C + matchDist C X`). For every configuration `C` and every
feasible trace `τ` (each configuration has a server at its request), folding the
work-function steps for the requests of `τ` over `w` gives at `X` at most
`w C + traceCost C τ + matchDist (lastConfig C τ) X`: the starting value, the
cost of serving `τ` from `C`, and the final relocation to `X`. -/
theorem workFn_le_of_feasible [Fintype P] [DecidableEq P] [NeZero k] :
    ∀ (τ : List (P × (Fin k → P))), (∀ p ∈ τ, ∃ i, p.2 i = p.1) →
      ∀ (w : (Fin k → P) → ℝ) (C X : Fin k → P),
        (∀ C X, w X ≤ w C + matchDist C X) →
        (τ.map Prod.fst).foldl (fun w r => wfStep r w) w X
          ≤ w C + traceCost C τ + matchDist (lastConfig C τ) X := by
  have hPres : ∀ (r : P) (w : (Fin k → P) → ℝ),
      (∀ C X, w X ≤ w C + matchDist C X) →
      ∀ C X, wfStep r w X ≤ wfStep r w C + matchDist C X := by
    intro r w hLip C X
    have hmem : ∀ Y ∈ Finset.univ.filter (fun Y : Fin k → P => ∃ i, Y i = r),
        wfStep r w X - matchDist C X ≤ w Y + matchDist Y C := by
      intro Y hYmem
      have hY : ∃ i, Y i = r := by
        simpa using hYmem
      have h1 := wfStep_le_of_cover r w X Y hY
      have h2 := matchDist_triangle Y C X
      linarith
    have hinf : wfStep r w X - matchDist C X ≤ wfStep r w C := by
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
    have hih := ih htl (wfStep r w) D X (hPres r w hLip)
    have hstep := wfStep_le_of_cover r w D D hD
    have hDD := matchDist_self D
    have hLipD := hLip C D
    linarith

/-- On a finite point type with `k ≥ 1`, the offline optimum of `kServer C₀`
on `σ` is at least the minimum over all configurations of `workFn C₀ σ`. -/
theorem ofReal_min_workFn_le_optCost [Fintype P] [DecidableEq P] [NeZero k] (C₀ : Fin k → P)
    (σ : List P) :
    ENNReal.ofReal (Finset.univ.inf' ⟨C₀, Finset.mem_univ C₀⟩ (workFn C₀ σ))
      ≤ optCost (kServer C₀) σ := by
  have hLip0 : ∀ C X : Fin k → P,
      matchDist C₀ X ≤ matchDist C₀ C + matchDist C X :=
    fun C X => matchDist_triangle C₀ C X
  unfold optCost
  apply le_iInf₂
  intro τ hτ
  obtain ⟨hfeas', hmap⟩ := hτ
  have hfeas : ∀ p ∈ τ, ∃ i, p.2 i = p.1 := hfeas'
  have hcost : (kServer C₀).cost τ = traceCost C₀ τ := rfl
  rw [hcost]
  apply ENNReal.ofReal_le_ofReal
  rw [← hmap]
  have hmin : Finset.univ.inf' ⟨C₀, Finset.mem_univ C₀⟩ (workFn C₀ (τ.map Prod.fst))
      ≤ workFn C₀ (τ.map Prod.fst) (lastConfig C₀ τ) :=
    Finset.inf'_le _ (Finset.mem_univ _)
  have hwork : workFn C₀ (τ.map Prod.fst) (lastConfig C₀ τ)
      ≤ matchDist C₀ C₀ + traceCost C₀ τ
        + matchDist (lastConfig C₀ τ) (lastConfig C₀ τ) :=
    workFn_le_of_feasible τ hfeas (matchDist C₀) C₀ (lastConfig C₀ τ) hLip0
  have h00 : matchDist C₀ C₀ = 0 := matchDist_self C₀
  have hlast : matchDist (lastConfig C₀ τ) (lastConfig C₀ τ) = 0 :=
    matchDist_self _
  have h1 : Finset.univ.inf' ⟨C₀, Finset.mem_univ C₀⟩ (workFn C₀ (τ.map Prod.fst))
      ≤ traceCost C₀ τ := by
    rw [h00, hlast] at hwork
    linarith
  exact_mod_cast h1

/-- Changing the starting configuration from `C` to `C₀` adds at most
`matchDist C₀ C` to the cost of a trace. -/
theorem traceCost_le (C C₀ : Fin k → P) (τ : List (P × (Fin k → P))) :
    traceCost C₀ τ ≤ matchDist C₀ C + traceCost C τ := by
  cases τ with
  | nil =>
    simp only [traceCost]
    have h := matchDist_nonneg C₀ C
    linarith
  | cons hd tl =>
    cases hd with
    | mk _ D =>
      simp only [traceCost]
      have h := matchDist_triangle C₀ C D
      linarith

/-- On a finite point type with `k ≥ 1`, for any function `w` (not necessarily
Lipschitz), request list `σ` and configuration `X`, there are a configuration
`C` and a feasible trace `τ` serving `σ` such that folding the work-function
steps for `σ` over `w` gives at `X` exactly
`w C + traceCost C τ + matchDist (lastConfig C τ) X`. -/
theorem exists_eq_workFn_fold [Fintype P] [DecidableEq P] [NeZero k] :
    ∀ (σ : List P) (w : (Fin k → P) → ℝ) (X : Fin k → P),
      ∃ (τ : List (P × (Fin k → P))) (C : Fin k → P),
        τ.map Prod.fst = σ ∧ (∀ p ∈ τ, ∃ i, p.2 i = p.1) ∧
          σ.foldl (fun w r => wfStep r w) w X
            = w C + traceCost C τ + matchDist (lastConfig C τ) X := by
  intro σ
  induction σ with
  | nil =>
    intro w X
    refine ⟨[], X, rfl, ?_, ?_⟩
    · intro p hp
      simp at hp
    · simp [traceCost, lastConfig, matchDist_self]
  | cons r σ ih =>
    intro w X
    obtain ⟨τ', C', hmap', hfeas', hfold'⟩ := ih (wfStep r w) X
    obtain ⟨Y, hYmem, hYeq⟩ := Finset.exists_mem_eq_inf'
      (s := Finset.univ.filter fun Y : Fin k → P => ∃ i, Y i = r)
      ⟨fun _ => r, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(0 : Fin k), trivial⟩⟩
      (fun Y => w Y + matchDist Y C')
    have hY : ∃ i, Y i = r := by simpa using hYmem
    have hW : wfStep r w C' = w Y + matchDist Y C' := by
      unfold wfStep
      exact hYeq
    have hLip1 : ∀ C X, wfStep r w X ≤ wfStep r w C + matchDist C X := by
      intro C X
      have hmem : ∀ Y ∈ Finset.univ.filter (fun Y : Fin k → P => ∃ i, Y i = r),
          wfStep r w X - matchDist C X ≤ w Y + matchDist Y C := by
        intro Y hYmem
        have hYr : ∃ i, Y i = r := by simpa using hYmem
        have h1 := wfStep_le_of_cover r w X Y hYr
        have h2 := matchDist_triangle Y C X
        linarith
      have hinf : wfStep r w X - matchDist C X ≤ wfStep r w C := by
        apply Finset.le_inf'
        intro Y hY
        exact hmem Y hY
      linarith
    have hUp := workFn_le_of_feasible τ' hfeas' (wfStep r w) Y X hLip1
    rw [hmap'] at hUp
    have hWY := wfStep_le_of_cover r w Y Y hY
    have hYY := matchDist_self Y
    have hcost := traceCost_le C' Y τ'
    cases τ' with
    | nil =>
      simp only [List.map_nil] at hmap'
      simp only [traceCost, lastConfig] at hfold' hUp
      refine ⟨(r, Y) :: [], Y, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, ← hmap']
      · intro p hp
        simp only [List.mem_singleton] at hp
        obtain rfl := hp
        exact hY
      · simp only [List.foldl_cons, traceCost, lastConfig]
        rw [hfold', hW, hYY]
        have htri := matchDist_triangle Y C' X
        linarith
    | cons hd tl =>
      cases hd with
      | mk r₁ D₁ =>
        have hlast : lastConfig Y ((r₁, D₁) :: tl)
            = lastConfig C' ((r₁, D₁) :: tl) := rfl
        rw [hlast] at hUp
        simp only [traceCost, lastConfig] at hfold' hUp hcost
        refine ⟨(r, Y) :: (r₁, D₁) :: tl, Y, ?_, ?_, ?_⟩
        · simp only [List.map_cons, hmap']
        · intro p hp
          rw [List.mem_cons] at hp
          cases hp with
          | inl hp =>
            obtain rfl := hp
            exact hY
          | inr hp => exact hfeas' p hp
        · simp only [List.foldl_cons, traceCost, lastConfig]
          rw [hfold', hW, hYY]
          linarith

/-- On a finite point type with `k ≥ 1`, the offline optimum of `kServer C₀` on
any request list `σ` equals the minimum over all configurations of
`workFn C₀ σ`. -/
theorem optCost_eq_ofReal_min_workFn [Fintype P] [DecidableEq P] [NeZero k]
    (C₀ : Fin k → P) (σ : List P) :
    optCost (kServer C₀) σ
      = ENNReal.ofReal (Finset.univ.inf' ⟨C₀, Finset.mem_univ C₀⟩ (workFn C₀ σ)) := by
  apply le_antisymm
  · obtain ⟨X₀, _, hX₀⟩ := Finset.exists_mem_eq_inf'
      ⟨C₀, Finset.mem_univ C₀⟩ (workFn C₀ σ)
    obtain ⟨τ, C, hmap, hfeas, hfold⟩ :=
      exists_eq_workFn_fold σ (matchDist C₀) X₀
    have hW : workFn C₀ σ X₀
        = matchDist C₀ C + traceCost C τ + matchDist (lastConfig C τ) X₀ :=
      hfold
    have hcost : traceCost C₀ τ ≤ matchDist C₀ C + traceCost C τ :=
      traceCost_le C C₀ τ
    have hnn := matchDist_nonneg (lastConfig C τ) X₀
    have hmin : traceCost C₀ τ
        ≤ Finset.univ.inf' ⟨C₀, Finset.mem_univ C₀⟩ (workFn C₀ σ) := by
      have h1 : workFn C₀ σ X₀
          = Finset.univ.inf' ⟨C₀, Finset.mem_univ C₀⟩ (workFn C₀ σ) := hX₀.symm
      rw [← h1, hW]
      linarith [hcost, hnn]
    have hle : optCost (kServer C₀) σ
        ≤ ENNReal.ofReal ((kServer C₀).cost τ) := by
      unfold optCost
      exact iInf₂_le τ ⟨hfeas, hmap⟩
    have hcostEq : (kServer C₀).cost τ = traceCost C₀ τ := rfl
    rw [hcostEq] at hle
    have hcast : ENNReal.ofReal (traceCost C₀ τ : ℝ)
        ≤ ENNReal.ofReal (Finset.univ.inf' ⟨C₀, Finset.mem_univ C₀⟩ (workFn C₀ σ)) :=
      ENNReal.ofReal_le_ofReal (by exact_mod_cast hmin)
    exact le_trans hle hcast
  · exact ofReal_min_workFn_le_optCost C₀ σ

/-- On a finite point type with `k ≥ 1`, each finite request list `σ` has an
optimal feasible trace: some feasible trace serving `σ` costs exactly the offline
optimum of `kServer C₀`. -/
theorem exists_feasible_trace_attains_optCost [Finite P] [NeZero k]
    (C₀ : Fin k → P) (σ : List P) :
    ∃ τ : List (P × (Fin k → P)), (∀ p ∈ τ, ∃ i, p.2 i = p.1) ∧ τ.map Prod.fst = σ ∧
      ENNReal.ofReal (traceCost C₀ τ : ℝ) = optCost (kServer C₀) σ := by
  classical
  have : Fintype P := Fintype.ofFinite P
  obtain ⟨X₀, _, hX₀⟩ := Finset.exists_mem_eq_inf'
    ⟨C₀, Finset.mem_univ C₀⟩ (workFn C₀ σ)
  obtain ⟨τ, C, hmap, hfeas, hfold⟩ :=
    exists_eq_workFn_fold σ (matchDist C₀) X₀
  refine ⟨τ, hfeas, hmap, ?_⟩
  have hW : workFn C₀ σ X₀
      = matchDist C₀ C + traceCost C τ + matchDist (lastConfig C τ) X₀ :=
    hfold
  have hcost : traceCost C₀ τ ≤ matchDist C₀ C + traceCost C τ :=
    traceCost_le C C₀ τ
  have hnn := matchDist_nonneg (lastConfig C τ) X₀
  have hmin : traceCost C₀ τ
      ≤ Finset.univ.inf' ⟨C₀, Finset.mem_univ C₀⟩ (workFn C₀ σ) := by
    have h1 : workFn C₀ σ X₀
        = Finset.univ.inf' ⟨C₀, Finset.mem_univ C₀⟩ (workFn C₀ σ) := hX₀.symm
    rw [← h1, hW]
    linarith [hcost, hnn]
  have hle : optCost (kServer C₀) σ
      ≤ ENNReal.ofReal ((kServer C₀).cost τ) := by
    unfold optCost
    exact iInf₂_le τ ⟨hfeas, hmap⟩
  have hcostEq : (kServer C₀).cost τ = traceCost C₀ τ := rfl
  rw [hcostEq] at hle
  have hge : ENNReal.ofReal (Finset.univ.inf' ⟨C₀, Finset.mem_univ C₀⟩ (workFn C₀ σ))
      ≤ optCost (kServer C₀) σ :=
    ofReal_min_workFn_le_optCost C₀ σ
  have hcast : ENNReal.ofReal (traceCost C₀ τ : ℝ)
      ≤ ENNReal.ofReal (Finset.univ.inf' ⟨C₀, Finset.mem_univ C₀⟩ (workFn C₀ σ)) :=
    ENNReal.ofReal_le_ofReal (by exact_mod_cast hmin)
  apply le_antisymm
  · exact le_trans hcast hge
  · exact hle

/-- On a finite point type with `k ≥ 1`, for any function `w`, one work-function
step for `r` is 1-Lipschitz in the matching distance:
`wfStep r w B ≤ wfStep r w A + matchDist A B`. -/
theorem wfStep_le_add_matchDist [Fintype P] [DecidableEq P] [NeZero k] (r : P)
    (w : (Fin k → P) → ℝ) (A B : Fin k → P) :
    wfStep r w B ≤ wfStep r w A + matchDist A B := by
  obtain ⟨Y, hYmem, hYeq⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.univ.filter fun Y : Fin k → P => ∃ i, Y i = r)
    ⟨fun _ => r, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(0 : Fin k), trivial⟩⟩
    (fun Y => w Y + matchDist Y A)
  have hAt : wfStep r w A = w Y + matchDist Y A := by
    unfold wfStep
    exact hYeq
  have hB := wfStep_le_of_cover r w B Y (by simpa using hYmem)
  have htri := matchDist_triangle Y A B
  rw [hAt]
  linarith

/-- On a finite point type with `k ≥ 1`, the work function after any request list
is 1-Lipschitz in the matching distance: `w B ≤ w A + matchDist A B`. -/
theorem workFn_le_add_matchDist [Fintype P] [DecidableEq P] [NeZero k] (C₀ : Fin k → P)
    (σ : List P) (A B : Fin k → P) :
    workFn C₀ σ B ≤ workFn C₀ σ A + matchDist A B := by
  have hgen : ∀ (σ : List P) (w : (Fin k → P) → ℝ) (A B : Fin k → P),
      (∀ A B, w B ≤ w A + matchDist A B) →
      σ.foldl (fun w r => wfStep r w) w B
        ≤ σ.foldl (fun w r => wfStep r w) w A + matchDist A B := by
    intro σ
    induction σ with
    | nil =>
      intro w A B hLip
      simp only [List.foldl_nil]
      exact hLip A B
    | cons r σ ih =>
      intro w A B hLip
      simp only [List.foldl_cons]
      exact ih _ A B (fun A B => wfStep_le_add_matchDist r w A B)
  simp only [workFn]
  exact hgen σ (matchDist C₀) A B (fun A B => matchDist_triangle C₀ A B)

/-- On a finite point type with `k ≥ 1`, the work function after any request list
satisfies `|w A - w B| ≤ matchDist A B`. -/
theorem abs_workFn_sub_le_matchDist [Fintype P] [DecidableEq P] [NeZero k] (C₀ : Fin k → P)
    (σ : List P) (A B : Fin k → P) :
    |workFn C₀ σ A - workFn C₀ σ B| ≤ matchDist A B := by
  have h1 := workFn_le_add_matchDist C₀ σ A B
  have h2 := workFn_le_add_matchDist C₀ σ B A
  have hcomm := matchDist_comm A B
  rw [abs_le]
  constructor <;> linarith

omit [MetricSpace P] in
/-- On a finite point type with `k ≥ 1`, a configuration with a server at `r`
that minimizes `g` among all such configurations (chosen classically). -/
noncomputable def argMinCover [Fintype P] [DecidableEq P] [NeZero k] (r : P)
    (g : (Fin k → P) → ℝ) : Fin k → P :=
  Classical.choose (Finset.exists_min_image (Finset.univ.filter fun Y => ∃ i, Y i = r) g
    ⟨fun _ => r, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(0 : Fin k), trivial⟩⟩)

omit [MetricSpace P] in
private theorem argMinCover_covers [Fintype P] [DecidableEq P] [NeZero k]
    (r : P) (g : (Fin k → P) → ℝ) : ∃ i, argMinCover r g i = r := by
  have h := Classical.choose_spec (Finset.exists_min_image
    (Finset.univ.filter fun Y => ∃ i, Y i = r) g
    ⟨fun _ => r, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(0 : Fin k), trivial⟩⟩)
  obtain ⟨hmem, -⟩ := h
  have hmem2 := Finset.mem_filter.mp hmem
  obtain ⟨-, hcov⟩ := hmem2
  exact hcov

omit [MetricSpace P] in
private theorem argMinCover_le [Fintype P] [DecidableEq P] [NeZero k]
    (r : P) (g : (Fin k → P) → ℝ) {Y : Fin k → P} (hY : ∃ i, Y i = r) :
    g (argMinCover r g) ≤ g Y := by
  have h := Classical.choose_spec (Finset.exists_min_image
    (Finset.univ.filter fun Y => ∃ i, Y i = r) g
    ⟨fun _ => r, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(0 : Fin k), trivial⟩⟩)
  obtain ⟨-, hle⟩ := h
  have hYmem : Y ∈ Finset.univ.filter (fun Y => ∃ i, Y i = r) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hY
  exact hle Y hYmem

/-- The work function algorithm as a state machine, on a finite point type with
`k ≥ 1` and initial configuration `C₀`: the state carries the current work
function and configuration; on request `r` it updates the work function by
`wfStep` and moves to a configuration with a server at `r` that minimizes the
new work value plus the matching distance from the current configuration. -/
noncomputable def wfaMachine [Fintype P] [DecidableEq P] [NeZero k] (C₀ : Fin k → P) :
    StateMachine P (Fin k → P) (((Fin k → P) → ℝ) × (Fin k → P)) where
  init := (matchDist C₀, C₀)
  step s r :=
    let w' := wfStep r s.1
    let C' := argMinCover r (fun Y => w' Y + matchDist s.2 Y)
    (C', (w', C'))

/-- The work function algorithm (Koutsoupias–Papadimitriou 1995) from `C₀` as a
deterministic online strategy, on a finite point type with `k ≥ 1`. -/
noncomputable def wfa [Fintype P] [DecidableEq P] [NeZero k] (C₀ : Fin k → P) :
    Strategy P (Fin k → P) :=
  haveI : Nonempty (Fin k → P) := ⟨C₀⟩
  (wfaMachine C₀).toStrategy

/-- On a finite point type with `k ≥ 1`, the work function algorithm is a feasible
k-server strategy: every answer has a server at its request. -/
theorem strategyFeasible_wfa [Fintype P] [DecidableEq P] [NeZero k] (C₀ : Fin k → P) :
    CompetitiveFramework.StrategyFeasible (kServer C₀) (wfa C₀) := by
  have : Nonempty (Fin k → P) := ⟨C₀⟩
  change StrategyFeasible (kServer C₀) ((wfaMachine C₀).toStrategy)
  apply StateMachine.strategyFeasible_toStrategy
  intro σ _
  have hgen : ∀ (σ : List P) (s : ((Fin k → P) → ℝ) × (Fin k → P)),
      ∀ p ∈ StateMachine.traceFrom (wfaMachine C₀) s σ, ∃ i, p.2 i = p.1 := by
    intro σ s
    induction σ generalizing s with
    | nil =>
      intro p hp
      simp [StateMachine.traceFrom] at hp
    | cons r σ ih =>
      intro p hp
      simp only [StateMachine.traceFrom, List.mem_cons] at hp
      cases hp with
      | inl hp =>
        obtain rfl := hp
        change ∃ i, argMinCover r
          (fun Y => wfStep r s.1 Y + matchDist s.2 Y) i = r
        exact argMinCover_covers r _
      | inr hp => exact ih _ p hp
  change ∀ p ∈ StateMachine.traceFrom (wfaMachine C₀) (wfaMachine C₀).init σ,
    ∃ i, p.2 i = p.1
  intro p hp
  exact hgen σ _ p hp

/-- With one server, on any metric space (finite or not), every feasible
strategy `A` is optimal: on every request list its cost equals the offline
optimum. The only feasible trace serving a request list moves the server to each
request in turn. -/
theorem optCost_eq_algCost_one (C₀ : Fin 1 → P) (A : Strategy P (Fin 1 → P))
    (hA : StrategyFeasible (kServer C₀) A) (σ : List P) :
    optCost (kServer C₀) σ = ENNReal.ofReal (algCost (kServer C₀) A σ) := by
  have huniq : ∀ (r : P) (Y : Fin 1 → P), (∃ i, Y i = r) → Y = fun _ => r := by
    intro r Y hY
    obtain ⟨i, hi⟩ := hY
    funext j
    rw [Subsingleton.elim j i]
    exact hi
  have htrace : ∀ (τ : List (P × (Fin 1 → P))) (σ : List P),
      (∀ p ∈ τ, ∃ i, p.2 i = p.1) → τ.map Prod.fst = σ →
      τ = σ.map fun r => (r, fun _ => r) := by
    intro τ σ hfeas hmap
    induction τ generalizing σ with
    | nil =>
      simp only [List.map_nil] at hmap
      subst hmap
      rfl
    | cons hd tl ih =>
      obtain ⟨r, C⟩ := hd
      have hC : ∃ i, C i = r := hfeas (r, C) (by simp)
      have htl : ∀ p ∈ tl, ∃ i, p.2 i = p.1 :=
        fun p hp => hfeas p (List.mem_cons_of_mem _ hp)
      simp only [List.map_cons] at hmap
      subst hmap
      have hY := huniq r C hC
      simp only [List.map_cons]
      rw [hY]
      congr 1
      exact ih _ htl rfl
  have hfeas_run : (kServer C₀).feasible (run A σ) := hA σ trivial
  have hmap_run : (run A σ).map Prod.fst = σ := run_map_fst _ _
  have hcanon_run : run A σ = σ.map fun r => (r, fun _ => r) :=
    htrace _ σ hfeas_run hmap_run
  have halg : algCost (kServer C₀) A σ
      = (kServer C₀).cost (σ.map fun r => (r, fun _ => r)) := by
    unfold algCost
    rw [hcanon_run]
  apply le_antisymm
  · change optCost (kServer C₀) σ ≤ ENNReal.ofReal ((kServer C₀).cost (run A σ))
    exact optCost_le _ hfeas_run hmap_run
  · unfold optCost
    apply le_iInf₂
    intro τ hτ
    obtain ⟨hfeas, hmap⟩ := hτ
    have hcanon : τ = σ.map fun r => (r, fun _ => r) := htrace τ σ hfeas hmap
    rw [halg, hcanon]

/-- With one server, on any metric space (finite or not), every feasible
strategy is strictly 1-competitive (ratio 1, additive constant 0). -/
theorem strictCompetitive_one (C₀ : Fin 1 → P) (A : Strategy P (Fin 1 → P))
    (hA : StrategyFeasible (kServer C₀) A) :
    StrictCompetitive (kServer C₀) A 1 := by
  refine ⟨zero_le_one, le_refl 0, hA, fun σ _ => ?_⟩
  rw [optCost_eq_algCost_one C₀ A hA σ]
  simp

/-- On a finite point type with one server, the work function algorithm is
optimal: on every request list its cost equals the offline optimum. This is
`optCost_eq_algCost_one` for this feasible strategy; with one server every
feasible strategy is optimal. -/
theorem optCost_eq_algCost_wfa_one [Fintype P] [DecidableEq P] (C₀ : Fin 1 → P)
    (σ : List P) :
    optCost (kServer C₀) σ
      = ENNReal.ofReal (algCost (kServer C₀) (wfa C₀) σ) :=
  optCost_eq_algCost_one C₀ (wfa C₀) (strategyFeasible_wfa C₀) σ

/-- On a finite point type with one server, the work function algorithm is
strictly 1-competitive (ratio 1, additive constant 0), as every feasible
one-server strategy is (`strictCompetitive_one`). -/
theorem strictCompetitive_wfa_one [Fintype P] [DecidableEq P] (C₀ : Fin 1 → P) :
    CompetitiveFramework.StrictCompetitive (kServer C₀) (wfa C₀) 1 :=
  strictCompetitive_one C₀ (wfa C₀) (strategyFeasible_wfa C₀)

end Cslib.Algorithms.Lean.Online.KServer
