/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.ContinentIsland.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Boundary states and equilibria -/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.ContinentIsland

/-- Both island alleles fixed, equation (3.2).

Source: Bürger and Akerman, [PMC3257863, equation (3.2)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
def island : State := ![1, 1, 0]

/-- Both continental alleles fixed, equation (3.3).

Source: Bürger and Akerman, [PMC3257863, equation (3.3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
def continent : State := ![0, 0, 0]

/-- The single-locus balance on the edge with only the first island allele present.
The formula is biologically admissible as a polymorphism at `0 < m < α`.

Source: Bürger and Akerman, [PMC3257863, equation (3.5)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
noncomputable def firstEdge (R : Rates) : State := ![1 - R.m / R.a, 0, 0]

/-- The single-locus balance on the edge with only the second island allele present.
The formula is biologically admissible as a polymorphism at `0 < m < β`.

Source: Bürger and Akerman, [PMC3257863, equation (3.9)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
noncomputable def secondEdge (R : Rates) : State := ![0, 1 - R.m / R.b, 0]

/-- The two coupling haplotypes coexist without recombination at positive migration below
`α+β`. The LD coordinate equals their product, not zero.

Source: Bürger and Akerman, [PMC3257863, equation (3.14)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
noncomputable def couplingEdge (R : Rates) : State :=
  let p := 1 - R.m / (R.a + R.b)
  ![p, p, p * (1 - p)]

/-- Both island alleles can remain fixed exactly when migration stops.

Source: Bürger and Akerman, [PMC3257863, §3.1.1 and equation (3.2)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

This is checked directly in the field. -/
theorem island_eq_iff (R : Rates) : IsEquilibrium R island ↔ R.m = 0 := by
  constructor
  · intro h
    have hh := congrFun h 0
    simpa [field, island] using hh
  · intro h
    funext i
    fin_cases i <;> simp [field, island, h]

/-- The completely continental state is an equilibrium at every migration rate.

Source: Bürger and Akerman, [PMC3257863, equation (3.3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
theorem continent_eq (R : Rates) : IsEquilibrium R continent := by
  funext i
  fin_cases i <;> simp [field, continent]

/-- On the first-locus edge a nonzero frequency is stationary only at `1−m/α`.

Source: Bürger and Akerman, [PMC3257863, equations (2.5a) and (3.5)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The one-locus factorization is derived here. -/
theorem firstEdge_root_iff (R : Rates) (ha : R.a ≠ 0) {p : ℝ} (hp : p ≠ 0) :
    IsEquilibrium R ![p, 0, 0] ↔ p = 1 - R.m / R.a := by
  have he : R.a * p * (1 - p) - R.m * p = p * (R.a * (1 - p) - R.m) := by ring
  constructor
  · intro h
    have hh := congrFun h 0
    have h0 : p * (R.a * (1 - p) - R.m) = 0 := by
      simpa [field, he] using hh
    have hf := (mul_eq_zero.mp h0).resolve_left hp
    have hdiv : R.m / R.a = 1 - p := (div_eq_iff ha).2 (by linarith)
    linarith
  · rintro rfl
    funext i
    fin_cases i <;> simp [field]
    field_simp [ha]
    ring

/-- On the second-locus edge a nonzero frequency is stationary only at `1−m/β`.

Source: Bürger and Akerman, [PMC3257863, equations (2.5b) and (3.9)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The one-locus factorization is derived here. -/
theorem secondEdge_root_iff (R : Rates) (hb : R.b ≠ 0) {q : ℝ} (hq : q ≠ 0) :
    IsEquilibrium R ![0, q, 0] ↔ q = 1 - R.m / R.b := by
  have he : R.b * q * (1 - q) - R.m * q = q * (R.b * (1 - q) - R.m) := by ring
  constructor
  · intro h
    have hh := congrFun h 1
    have h0 : q * (R.b * (1 - q) - R.m) = 0 := by
      simpa [field, he] using hh
    have hf := (mul_eq_zero.mp h0).resolve_left hq
    have hdiv : R.m / R.b = 1 - q := (div_eq_iff hb).2 (by linarith)
    linarith
  · rintro rfl
    funext i
    fin_cases i <;> simp [field]
    field_simp [hb]
    ring

/-- The first marginal polymorphism is feasible and stationary at positive migration below
its own selection advantage.

Source: Bürger and Akerman, [PMC3257863, §3.1.2, equation (3.5)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
theorem firstEdge_equilibrium (R : Rates) (hm : 0 < R.m) (hma : R.m < R.a) :
    Feasible (firstEdge R) ∧ OnBoundary (firstEdge R) ∧ IsEquilibrium R (firstEdge R) := by
  have ha := hm.trans hma
  have hlt : R.m / R.a < 1 := (div_lt_one ha).2 hma
  have hn : 0 ≤ R.m / R.a := div_nonneg hm.le ha.le
  refine ⟨(feasible_iff_gametes _).2 ?_, ⟨(true, true), by simp [gametes, firstEdge]⟩,
    (firstEdge_root_iff R ha.ne' (sub_pos.2 hlt).ne').2 rfl⟩
  rintro ⟨i, j⟩
  cases i <;> cases j <;> simp [firstEdge, gametes, hn, hlt.le]

/-- The second marginal polymorphism is feasible and stationary at positive migration below
its own selection advantage.

Source: Bürger and Akerman, [PMC3257863, §3.1.2, equation (3.9)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
theorem secondEdge_equilibrium (R : Rates) (hm : 0 < R.m) (hmb : R.m < R.b) :
    Feasible (secondEdge R) ∧ OnBoundary (secondEdge R) ∧ IsEquilibrium R (secondEdge R) := by
  have hb := hm.trans hmb
  have hlt : R.m / R.b < 1 := (div_lt_one hb).2 hmb
  have hn : 0 ≤ R.m / R.b := div_nonneg hm.le hb.le
  refine ⟨(feasible_iff_gametes _).2 ?_, ⟨(true, true), by simp [gametes, secondEdge]⟩,
    (secondEdge_root_iff R hb.ne' (sub_pos.2 hlt).ne').2 rfl⟩
  rintro ⟨i, j⟩
  cases i <;> cases j <;> simp [secondEdge, gametes, hn, hlt.le]

/-- The coupling polymorphism is feasible and an equilibrium when there is no recombination
and positive migration below the combined selection advantage.

Source: Bürger and Akerman, [PMC3257863, §3.1.3, equation (3.14)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
theorem couplingEdge_equilibrium (R : Rates) (hr : R.r = 0)
    (hm : 0 < R.m) (hms : R.m < R.a + R.b) :
    Feasible (couplingEdge R) ∧ OnBoundary (couplingEdge R) ∧ IsEquilibrium R (couplingEdge R) := by
  let p := 1 - R.m / (R.a + R.b)
  have hs := hm.trans hms
  have hp0 : 0 < p := sub_pos.2 ((div_lt_one hs).2 hms)
  have hp1 : p < 1 := sub_lt_self _ (div_pos hm hs)
  have hmp : (R.a + R.b) * (1 - p) = R.m := by
    dsimp [p]
    rw [sub_sub_cancel, mul_comm, div_mul_cancel₀ _ hs.ne']
  change Feasible ![p, p, p * (1 - p)] ∧ OnBoundary ![p, p, p * (1 - p)] ∧
    IsEquilibrium R ![p, p, p * (1 - p)]
  refine ⟨(feasible_iff_gametes _).2 ?_, ⟨(true, false), by simp [gametes]⟩, ?_⟩
  · rintro ⟨i, j⟩
    cases i <;> cases j <;> simp [gametes] <;>
      nlinarith only [hp0, hp1, mul_nonneg hp0.le (sub_nonneg.mpr hp1.le), sq_nonneg (1 - p)]
  · funext i
    have hm' : R.m = (R.a + R.b) * (1 - p) := hmp.symm
    fin_cases i <;> simp [field, hr, hm'] <;> ring

/-- At equal selection coefficients and with no migration or recombination, a half-and-half
mixture of the two repulsion haplotypes is stationary despite containing both island alleles.

Source: Bürger and Akerman, [PMC3257863, equations (2.3)–(2.5) and §3.4.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

This counterexample to unconditional convergence in §3.4.1 is derived here by substitution. -/
theorem repulsion_equilibrium (a : ℝ) :
    IsEquilibrium ⟨a, a, 0, 0⟩ ![(1 / 2 : ℝ), 1 / 2, -1 / 4] := by
  funext i
  fin_cases i <;> simp [field] <;> ring

end Domains.Biology.PopulationGenetics.ContinentIsland
