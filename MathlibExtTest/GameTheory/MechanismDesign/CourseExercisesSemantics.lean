/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
meta import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGap

/-!
# Course exercises: finite semantics on explicit instances (weeks 1, 3, 4, 5 and 7)

Kernel evaluations, in the general compiler's exact-rational semantics, of the lesson instances:
the posted offer and giveaway of week 1; the Bayesian-but-not-dominant table and the two
correlated priors with equal marginals of week 3; payments that relax incentives in the week-7
instance (weeks 4 and 7); and the prior-weighted objective of week 5.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesSemantics

open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP

/-! ### One buyer, values `1` (type 0) and `3` (type 1); outcome `1` is a sale -/

abbrev T1 : Fin 1 → Type := fun _ => Fin 2

def saleValue (θ : Fin 2) (o : Fin 2) : ℚ := if o = 1 then (if θ = 0 then 1 else 3) else 0

/-- Equal prior with outcome weights `w` and charge weight `c` (both already prior-weighted). -/
def buyer (w : Profile T1 → Fin 2 → ℚ) (c : ℚ) : Instance (Fin 1) T1 (Fin 2) ℚ where
  value _ θ o := saleValue θ o
  outside _ _ := 0
  allowed _ _ := true
  prior _ := 1 / 2
  outcomeWeight := w
  chargeWeight _ _ := c

/-- Expected revenue: charge weight `1/2`. -/
def revenueI := buyer (fun _ _ => 0) (1 / 2)
/-- Expected welfare: outcome weight `1/2 * value`, charges ignored. -/
def welfareI := buyer (fun r o => 1 / 2 * saleValue (r 0) o) 0

/-- Posted price `p`: types with value at least `p` buy. -/
def postedQ (p : ℚ) (r : Profile T1) (o : Fin 2) : ℚ :=
  if p ≤ saleValue (r 0) 1 then (if o = 1 then 1 else 0) else (if o = 0 then 1 else 0)
def postedT (p : ℚ) (r : Profile T1) (_ : Fin 1) : ℚ := if p ≤ saleValue (r 0) 1 then p else 0

/-- **Exercise 1.3.** Posted price `2`: revenue `1`, welfare `3/2`; utilities `0` and `1`. -/
theorem ex1_3_posted_two :
    objective revenueI (postedQ 2) (postedT 2) = 1 ∧
      objective welfareI (postedQ 2) (postedT 2) = 3 / 2 ∧
      utility revenueI (postedQ 2) (postedT 2) 0 0 (fun _ => 0) = 0 ∧
      utility revenueI (postedQ 2) (postedT 2) 0 1 (fun _ => 1) = 1 := by
  decide +kernel

/-- **Exercise 1.3.** The giveaway: revenue `0`, welfare `2`. -/
theorem ex1_3_giveaway :
    objective revenueI (postedQ 0) (postedT 0) = 0 ∧
      objective welfareI (postedQ 0) (postedT 0) = 2 := by
  decide +kernel

/-- **Exercise 5.5.** With `P(H) = 1/4`, prior-weighted revenue ranks price `1` above price `3`
(`1 > 3/4`); dropping the prior (`t_L + t_H`) reverses the ranking (`2 < 3`). -/
def quarterI : Instance (Fin 1) T1 (Fin 2) ℚ :=
  { revenueI with prior := fun r => if r 0 = 0 then 3 / 4 else 1 / 4,
                  chargeWeight := fun r _ => if r 0 = 0 then 3 / 4 else 1 / 4 }
def unweightedI : Instance (Fin 1) T1 (Fin 2) ℚ := { quarterI with chargeWeight := fun _ _ => 1 }

theorem ex5_5_prior_in_objective :
    objective quarterI (postedQ 1) (postedT 1) = 1 ∧
      objective quarterI (postedQ 3) (postedT 3) = 3 / 4 ∧
      objective unweightedI (postedQ 1) (postedT 1) = 2 ∧
      objective unweightedI (postedQ 3) (postedT 3) = 3 := by
  decide +kernel

/-! ### Week 3: agent 0 is the buyer, agent 1 is a dummy with types `x = 0`, `y = 1` -/

abbrev T2 : Fin 2 → Type := fun _ => Fin 2

def dummyI (p : Profile T2 → ℚ) : Instance (Fin 2) T2 (Fin 2) ℚ where
  value i θ o := if i = 0 then saleValue θ o else 0
  outside _ _ := 0
  allowed _ _ := true
  prior := p
  outcomeWeight _ _ := 0
  chargeWeight _ _ := 0

/-- Agent 0's contract `(sale probability, charge)` at each profile of Exercise 3.2. -/
def m1 (r : Profile T2) : ℚ × ℚ :=
  if r 0 = 0 then (if r 1 = 0 then (1, 0) else (0, 0)) else (1, 1)
/-- Exercise 3.3: the high entries `(1, 4)` at `x` and `(1, 0)` at `y`. -/
def m2 (r : Profile T2) : ℚ × ℚ :=
  if r 0 = 0 then m1 r else (if r 1 = 0 then (1, 4) else (1, 0))

def tableQ (m : Profile T2 → ℚ × ℚ) (r : Profile T2) (o : Fin 2) : ℚ :=
  if o = 1 then (m r).1 else 1 - (m r).1
def tableT (m : Profile T2 → ℚ × ℚ) (r : Profile T2) (i : Fin 2) : ℚ :=
  if i = 0 then (m r).2 else 0

def uniform : Profile T2 → ℚ := fun _ => 1 / 4
/-- `C1`: mass `1/2` on `(H, y)` and on `(L, x)`. -/
def c1 : Profile T2 → ℚ := fun r =>
  if (r 0 = 1 ∧ r 1 = 1) ∨ (r 0 = 0 ∧ r 1 = 0) then 1 / 2 else 0
/-- `C2`: mass `1/2` on `(H, x)` and on `(L, y)`. -/
def c2 : Profile T2 → ℚ := fun r =>
  if (r 0 = 1 ∧ r 1 = 0) ∨ (r 0 = 0 ∧ r 1 = 1) then 1 / 2 else 0

/-- **Exercise 3.2.** Under the uniform prior the table is BIC and ex-post IR but not DSIC. -/
theorem ex3_2 :
    IsBIC (dummyI uniform) (tableQ m1) (tableT m1) ∧
      IsExPostIR (dummyI uniform) (tableQ m1) (tableT m1) ∧
      ¬ IsDSIC (dummyI uniform) (tableQ m1) (tableT m1) := by
  unfold IsBIC IsExPostIR IsDSIC
  decide +kernel

/-- **Exercise 3.3.** Interim IR but not ex-post IR. -/
theorem ex3_3 :
    IsInterimIR (dummyI uniform) (tableQ m2) (tableT m2) ∧
      ¬ IsExPostIR (dummyI uniform) (tableQ m2) (tableT m2) := by
  unfold IsInterimIR IsExPostIR
  decide +kernel

/-- **Exercise 3.4.** `C1` and `C2` have the same (uniform) marginals; the table is BIC under
`C1` and not under `C2`. -/
theorem ex3_4 :
    (∀ a : Fin 2, ∑ r ∈ fiber (0 : Fin 2) a, c1 r = 1 / 2 ∧
        ∑ r ∈ fiber (0 : Fin 2) a, c2 r = 1 / 2 ∧
        ∑ r ∈ fiber (1 : Fin 2) a, c1 r = 1 / 2 ∧
        ∑ r ∈ fiber (1 : Fin 2) a, c2 r = 1 / 2) ∧
      IsBIC (dummyI c1) (tableQ m1) (tableT m1) ∧ ¬ IsBIC (dummyI c2) (tableQ m1) (tableT m1) := by
  unfold IsBIC
  decide +kernel

/-- **Week 3 independent problem.** Under `C1` the violation at the zero-mass profile `(H, x)`
is invisible to every Bayesian row (the table is BIC) but visible to DSIC. -/
theorem ex3_indep :
    c1 (fun i => if i = 0 then 1 else 0) = 0 ∧ IsBIC (dummyI c1) (tableQ m1) (tableT m1) ∧
      ¬ IsDSIC (dummyI c1) (tableQ m1) (tableT m1) := by
  unfold IsBIC IsDSIC
  decide +kernel

/-! ### Weeks 4 and 7: payments relax incentives in the gap instance -/

def gapValue (θ : Fin 2) (o : Fin 3) : ℚ := if θ = 0 then ![3, 2, 0] o else ![3, 1, 0] o

/-- The week-7 instance; the designer scores `(L, B)` and `(H, A)`, charges ignored. -/
def gapI : Instance (Fin 1) T1 (Fin 3) ℚ where
  value _ θ o := gapValue θ o
  outside _ _ := 0
  allowed _ _ := true
  prior _ := 1 / 2
  outcomeWeight r o := if (r 0 = 0 ∧ o = 1) ∨ (r 0 = 1 ∧ o = 0) then 1 / 2 else 0
  chargeWeight _ _ := 0

def detQ (r : Profile T1) (o : Fin 3) : ℚ :=
  if r 0 = 0 then (if o = 1 then 1 else 0) else (if o = 0 then 1 else 0)
def chargeT (tL tH : ℚ) (r : Profile T1) (_ : Fin 1) : ℚ := if r 0 = 0 then tL else tH

/-- **Exercises 4.3 and 7.4.** With charges `t_L = 0`, `t_H = 1` the deterministic rule
`L ↦ B`, `H ↦ A` is DSIC and ex-post IR with score `1`; without charges it is not DSIC. -/
theorem ex4_3_ex7_4 :
    IsDSIC gapI detQ (chargeT 0 1) ∧ IsExPostIR gapI detQ (chargeT 0 1) ∧
      objective gapI detQ (chargeT 0 1) = 1 ∧ ¬ IsDSIC gapI detQ (chargeT 0 0) := by
  unfold IsDSIC IsExPostIR
  decide +kernel

/-! ### Week 4 independent problem -/

/-- **Week 4 independent problem.** In the canonical encoding the negative charge part vanishes
exactly when the charge is nonnegative. -/
theorem ex4_indep {ι : Type} {Θ : ι → Type} {O : Type} (Q : Profile Θ → O → ℚ)
    (t : Profile Θ → ι → ℚ) (r : Profile Θ) (i : ι) :
    encode Q t (.inr (.inr (r, i))) = 0 ↔ 0 ≤ t r i := by
  simp only [encode]
  constructor
  · intro h
    have := le_max_left (-t r i) 0
    linarith
  · intro h
    exact max_eq_right (by linarith)

/-! ### Exercise 7.2(a): the constant maps of the week-7 table -/

section WeekSeven

open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGap (table prior Types)

/-- **Exercise 7.2(a).** On the week-7 table under its uniform prior, every constant payment-free
outcome map is feasible (it chooses allowed outcomes, is dominant-strategy incentive compatible
and gives each type at least the outside option `0`); the constants `A`, `B`, `C` score `1/2`,
`1/2` and `0`, whatever the charge weights; and `1/2` is the largest score of any feasible
payment-free deterministic map, attained by the constants `A` and `B`. -/
theorem ex7_2a_constants (w : Reports Types → Unit → ℝ) :
    (∀ o : Fin 3,
      Feasible table.allowR table.valueR table.outsideR (diracRule (fun _ ↦ o) 0)) ∧
      _root_.MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.objective prior table.scoreR w
          (diracRule (fun _ ↦ 0) 0) = 1 / 2 ∧
      _root_.MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.objective prior table.scoreR w
          (diracRule (fun _ ↦ 1) 0) = 1 / 2 ∧
      _root_.MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.objective prior table.scoreR w
          (diracRule (fun _ ↦ 2) 0) = 0 ∧
      IsGreatest {s | ∃ a : Reports Types → Fin 3,
        Feasible table.allowR table.valueR table.outsideR (diracRule a 0) ∧
          _root_.MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.objective prior
            table.scoreR w (diracRule a 0) = s} (1 / 2) := by
  have hval (o : Fin 3) :
      _root_.MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.objective prior table.scoreR w
        (diracRule (fun _ ↦ o) 0) = ![1 / 2, 1 / 2, 0] o := by
    rw [objective_diracRule_zero, DeterministicGap.sum_profile]
    simp only [DeterministicGap.prior_weights, RationalTable.scoreR, table, DeterministicGap.prof]
    fin_cases o <;> norm_num
  have hfeas (o : Fin 3) :
      Feasible table.allowR table.valueR table.outsideR (diracRule (fun _ ↦ o) 0) := by
    refine (feasible_diracRule_zero_iff _ _ _ _).2 ⟨fun _ ↦ rfl, fun _ _ _ ↦ le_rfl, ?_⟩
    intro f hf i r
    simp only [table, RationalTable.outsideR, Option.map_some, Option.mem_def,
      Option.some.injEq] at hf
    subst hf
    rw [DeterministicGap.eq_prof r]
    generalize r () = x
    simp only [RationalTable.valueR, table, DeterministicGap.prof]
    fin_cases x <;> fin_cases o <;> norm_num
  refine ⟨hfeas, by rw [hval]; rfl, by rw [hval]; rfl, by rw [hval]; rfl, ⟨⟨_, hfeas 1, by
    rw [hval]; rfl⟩, ?_⟩⟩
  rintro s ⟨a, ha, rfl⟩
  exact DeterministicGap.objective_le_half ((feasible_diracRule_zero_iff _ _ _ _).1 ha).2.1 w

end WeekSeven

end MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesSemantics
