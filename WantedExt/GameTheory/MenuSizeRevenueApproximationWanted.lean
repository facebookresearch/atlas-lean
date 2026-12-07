/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.ENat.Lattice
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Wanted: menu-size-restricted revenue and revenue approximation complexity
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MathlibExt.GameTheory.MenuSizeRevenueApproximationWanted

abbrev Values (n : ℕ) := Fin n → ℝ≥0

abbrev Allocation (n : ℕ) := Fin n → Set.Icc (0 : ℝ) 1

abbrev Outcome (n : ℕ) := Allocation n × ℝ≥0

def nullOutcome (n : ℕ) : Outcome n :=
  (fun _ => ⟨0, le_rfl, zero_le_one⟩, 0)

def utility (n : ℕ) (e : Outcome n) (v : Values n) : ℝ :=
  (∑ i, (e.1 i : ℝ) * (v i : ℝ)) - (e.2 : ℝ)

structure Mechanism (n : ℕ) where
  allocation : Values n → Allocation n
  payment : Values n → ℝ≥0
  allocation_measurable : Measurable allocation
  payment_measurable : Measurable payment

def Mechanism.outcome (n : ℕ) (m : Mechanism n) (v : Values n) : Outcome n :=
  (m.allocation v, m.payment v)

def IsICIR (n : ℕ) (m : Mechanism n) : Prop :=
  (∀ v w, utility n (m.outcome n w) v ≤ utility n (m.outcome n v) v) ∧
    ∀ v, 0 ≤ utility n (m.outcome n v) v

noncomputable def mechanismRevenue (n : ℕ) (m : Mechanism n)
    (F : ProbabilityMeasure (Values n)) : ℝ≥0∞ :=
  ∫⁻ v, (m.payment v : ℝ≥0∞) ∂(F : Measure (Values n))

noncomputable def revenue (n : ℕ) (F : ProbabilityMeasure (Values n)) : ℝ≥0∞ :=
  ⨆ (m : Mechanism n) (_ : IsICIR n m), mechanismRevenue n m F

/-- A finite set of outcomes together with its fixed tie order. -/
structure Menu (n : ℕ) where
  entries : List (Outcome n)
  nodup : entries.Nodup
  null_mem : nullOutcome n ∈ entries

def Menu.size (n : ℕ) (M : Menu n) : ℕ := M.entries.length - 1

noncomputable def Menu.index (n : ℕ) (M : Menu n) (e : Outcome n) : ℕ := by
  classical
  exact M.entries.idxOf e

noncomputable def better (n : ℕ) (v : Values n) (e f : Outcome n) : Outcome n := by
  classical
  exact if utility n e v < utility n f v ∨
      (utility n e v = utility n f v ∧ e.2 < f.2) then f else e

noncomputable def Menu.choose (n : ℕ) (M : Menu n) (v : Values n) : Outcome n :=
  M.entries.foldl (better n v) (M.entries.headD (nullOutcome n))

noncomputable def menuRevenue (n : ℕ) (M : Menu n)
    (F : ProbabilityMeasure (Values n)) : ℝ≥0∞ :=
  ∫⁻ v, ((M.choose n v).2 : ℝ≥0∞) ∂(F : Measure (Values n))

noncomputable def restrictedRevenue (n C : ℕ)
    (F : ProbabilityMeasure (Values n)) : ℝ≥0∞ :=
  ⨆ (M : Menu n) (_ : M.size n ≤ C), menuRevenue n M F

noncomputable def realRestrictedRevenue (n : ℕ) (C : ℝ)
    (F : ProbabilityMeasure (Values n)) : ℝ≥0∞ :=
  restrictedRevenue n ⌊C⌋₊ F

noncomputable def independentValues (n : ℕ)
    (F : Fin n → ProbabilityMeasure ℝ≥0) : ProbabilityMeasure (Values n) :=
  ProbabilityMeasure.pi F

def Enough (n C : ℕ) (ε : ℝ) : Prop :=
  ∀ F : Fin n → ProbabilityMeasure ℝ≥0,
    ENNReal.ofReal (1 - ε) * revenue n (independentValues n F) ≤
      restrictedRevenue n C (independentValues n F)

def RealEnough (n : ℕ) (C ε : ℝ) : Prop := 0 ≤ C ∧ Enough n ⌊C⌋₊ ε

noncomputable def approximationComplexity (n : ℕ) (ε : ℝ) : ℕ∞ :=
  sInf ((fun C : ℕ => (C : ℕ∞)) '' {C | Enough n C ε})

def Maximizes (n : ℕ) (M : Set (Outcome n)) (s : Values n → Outcome n) : Prop :=
  ∀ v, s v ∈ M ∧ ∀ e ∈ M, utility n e v ≤ utility n (s v) v

/-- Alternative tie rules must select measurable utility maximizers, so their revenues exist. -/
def IsFiniteTieRule (n : ℕ) (s : Menu n → Values n → Outcome n) : Prop :=
  ∀ M, Measurable (s M) ∧ Maximizes n {e | e ∈ M.entries} (s M)

noncomputable def restrictedRevenueWith (n C : ℕ)
    (s : Menu n → Values n → Outcome n) (F : ProbabilityMeasure (Values n)) : ℝ≥0∞ :=
  ⨆ (M : Menu n) (_ : M.size n ≤ C),
    ∫⁻ v, ((s M v).2 : ℝ≥0∞) ∂(F : Measure (Values n))

/-- For infinite menus, this condition is imposed only on ranges of IC and IR mechanisms,
which already supply utility maximizers. No highest-price maximizer is assumed to exist. -/
def IsMechanismTieRule (n : ℕ)
    (s : Set (Outcome n) → Values n → Outcome n) : Prop :=
  ∀ m : Mechanism n, IsICIR n m →
    Measurable (s (Set.range (m.outcome n))) ∧
      Maximizes n (Set.range (m.outcome n)) (s (Set.range (m.outcome n)))

noncomputable def revenueWith (n : ℕ)
    (s : Set (Outcome n) → Values n → Outcome n)
    (F : ProbabilityMeasure (Values n)) : ℝ≥0∞ :=
  ⨆ (m : Mechanism n) (_ : IsICIR n m),
    ∫⁻ v, ((s (Set.range (m.outcome n)) v).2 : ℝ≥0∞) ∂(F : Measure (Values n))

def HighestPrice (n : ℕ) (m : Mechanism n) : Prop :=
  ∀ v w, utility n (m.outcome n w) v = utility n (m.outcome n v) v →
    m.payment w ≤ m.payment v

noncomputable def highestPriceRevenue (n : ℕ)
    (F : ProbabilityMeasure (Values n)) : ℝ≥0∞ :=
  ⨆ (m : Mechanism n) (_ : IsICIR n m) (_ : HighestPrice n m), mechanismRevenue n m F

/-- **Menu-size-restricted revenue and revenue approximation complexity.** Outcomes have
nonnegative prices and allocations in `[0,1]`; mechanisms have Borel-measurable allocation
and payment rules and satisfy IC against every report and IR at every type. The definitions
above use nonnegative Lebesgue integrals and extended-nonnegative suprema, without finiteness
or attainment assumptions. Menus contain the null outcome once, which is excluded from the
budget. Selection maximizes utility, then price, then prefers the earlier list entry.

Restricted revenue is monotone and bounded by unrestricted revenue; real budgets use their
natural floor. For independent, possibly unbounded nonnegative marginal distributions,
`Enough` expresses the uniform `(1 - ε)` guarantee, including infinite revenue. Complexity
is the least sufficient natural budget, or infinity if none exists; equivalently it is the
least sufficient nonnegative real budget. No finiteness theorem is assumed here.

The tie-invariance clauses quantify over measurable utility-maximizing rules, as required
to define their expected payments. Unrestricted menus are ranges of measurable IC and IR
mechanisms; arbitrary infinite menus need not have utility maximizers or highest-price
maximizers. The supremum over mechanisms with highest-price selection is nevertheless the
same unrestricted revenue. Remaining ties between equal-price outcomes do not affect payment.

Source: M. Babaioff, Y. A. Gonczarowski and N. Nisan, *The menu-size complexity of revenue
approximation*, Games and Economic Behavior 134 (2022), 281–307,
doi:10.1016/j.geb.2021.03.001; arXiv:1604.06580v4, Definitions 1.1, 1.2, 2.2–2.4,
footnotes 12–14 and 34, and Appendices B.1–B.2. -/
theorem_wanted menu_size_revenue_approximation_spec (n : ℕ) (hn : 1 ≤ n)
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (∀ M : Menu n, Measurable (M.choose n) ∧
      Maximizes n {e | e ∈ M.entries} (M.choose n) ∧
      (∀ v w, utility n (M.choose n w) v ≤ utility n (M.choose n v) v) ∧
      (∀ v, 0 ≤ utility n (M.choose n v) v) ∧
      ∀ v e, e ∈ M.entries → utility n e v = utility n (M.choose n v) v →
        e.2 ≤ (M.choose n v).2 ∧
          (e.2 = (M.choose n v).2 →
            M.index n (M.choose n v) ≤ M.index n e)) ∧
    (∀ F : ProbabilityMeasure (Values n),
      Monotone (fun C => restrictedRevenue n C F) ∧
      Monotone (fun C : ℝ => realRestrictedRevenue n C F) ∧
      (∀ C, restrictedRevenue n C F ≤ revenue n F) ∧
      (∀ C : ℝ, 0 ≤ C → realRestrictedRevenue n C F = restrictedRevenue n ⌊C⌋₊ F)) ∧
    (ENNReal.ofReal (1 - ε) * (⊤ : ℝ≥0∞) = ⊤) ∧
    (∀ C : ℕ, approximationComplexity n ε ≤ (C : ℕ∞) ↔ Enough n C ε) ∧
    (approximationComplexity n ε = ⊤ ↔ ¬ ∃ C : ℕ, Enough n C ε) ∧
    (∀ C D : ℕ, C ≤ D → Enough n C ε → Enough n D ε) ∧
    (∀ C : ℕ, approximationComplexity n ε = (C : ℕ∞) →
      RealEnough n (C : ℝ) ε ∧
        (∀ D : ℝ, RealEnough n D ε → (C : ℝ) ≤ D) ∧
        ∀ D : ℝ, (C : ℝ) ≤ D → RealEnough n D ε) ∧
    (∀ (s : Menu n → Values n → Outcome n), IsFiniteTieRule n s →
      ∀ (C : ℕ) (F : ProbabilityMeasure (Values n)),
        restrictedRevenueWith n C s F = restrictedRevenue n C F) ∧
    (∀ (s : Set (Outcome n) → Values n → Outcome n), IsMechanismTieRule n s →
      ∀ F : ProbabilityMeasure (Values n), revenueWith n s F = revenue n F) ∧
    (∀ F : ProbabilityMeasure (Values n), highestPriceRevenue n F = revenue n F)

end MathlibExt.GameTheory.MenuSizeRevenueApproximationWanted
