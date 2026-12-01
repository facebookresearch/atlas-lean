/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
EP-791 (Erdős): Additive-basis square-root asymptotic. Optimal additive
bases of [0,n] have size asymptotic to 2√n as n → ∞.
DISPROVED: Mrose [Mr79] gave limsup g(n)^2/n ≤ 7/2
(see erdosproblems.com/791); the estimation problem remains open.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.AdditiveBasisSqrtAsymptoticWanted

/-! Source record `EP-791`. -/

/-- A finite set is an additive basis of [0,n] if it lies in [0,n] and
every m ≤ n is a sum a + b of two of its elements. -/
def IsAdditiveBasis (A : Finset ℕ) (n : ℕ) : Prop :=
  A ⊆ Finset.range (n + 1) ∧
    ∀ m ∈ Finset.range (n + 1), ∃ a ∈ A, ∃ b ∈ A, a + b = m

/-- Every [0,n] has an additive basis (namely itself). -/
theorem basisNonempty (n : ℕ) :
    ∃ k, ∃ A : Finset ℕ, A.card = k ∧ IsAdditiveBasis A n := by
  refine ⟨(Finset.range (n + 1)).card, Finset.range (n + 1), rfl,
    Finset.Subset.rfl, ?_⟩
  intro m hm
  exact ⟨m, hm, 0, Finset.mem_range.mpr (Nat.zero_lt_succ n),
    Nat.add_zero m⟩

/-- The optimal additive-basis size of [0,n]: the minimum |A| over
additive bases A. -/
noncomputable def optimalSize (n : ℕ) : ℕ :=
  @Nat.find (fun k => ∃ A : Finset ℕ, A.card = k ∧ IsAdditiveBasis A n)
    (fun _ => Classical.propDecidable _) (basisNonempty n)

/-- The minimum is attained: some basis has cardinality `optimalSize n`. -/
theorem exists_basis_card_optimalSize (n : ℕ) :
    ∃ A : Finset ℕ, A.card = optimalSize n ∧ IsAdditiveBasis A n :=
  @Nat.find_spec (fun k => ∃ A : Finset ℕ, A.card = k ∧ IsAdditiveBasis A n)
    (fun _ => Classical.propDecidable _) (basisNonempty n)

/-- The minimum is a lower bound for every basis cardinality. -/
theorem optimalSize_le_card (n : ℕ) (A : Finset ℕ)
    (h : IsAdditiveBasis A n) : optimalSize n ≤ A.card :=
  @Nat.find_min' (fun k => ∃ A : Finset ℕ, A.card = k ∧ IsAdditiveBasis A n)
    (fun _ => Classical.propDecidable _) (basisNonempty n) (A.card) ⟨A, rfl, h⟩

/-- [EP-791] Optimal sizes are asymptotic to 2√n. -/
def conjecture : Prop :=
  Filter.Tendsto (fun n => (optimalSize n : ℝ) / (2 * Real.sqrt n))
    Filter.atTop (nhds 1)

-- Carried source audit `EP-791` (see the Moved/ record).

/--
Resolved false: The site records that Mrose (1979) disproved g(n) ~ 2 sqrt n with g(n)^2 <=
(7/2) n; the current best bound is g(n)^2 <= (3.458... + o(1)) n (Kohonen). So limsup g(n)/(2
sqrt n) <= sqrt(3.5)/2 ≈ 0.935 < 1 and the Lean Tendsto-to-1 target is false. The Lean basis
definition (A ⊆ [0,n], every m <= n equal to a + b with a, b in A) matches the source. The
database lists #791 as open, but only because of 'Estimate g(n)', which is not formalized. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: T. F. Bloom, Erdos Problem #791 (last edited 24 Sep 2025),
https://www.erdosproblems.com/791; A. Mrose, Untere Schranken fur die Reichweiten von
Extremalbasen fester Ordnung, Abh. Math. Semin. Univ. Hamb. 48 (1979) 118-124,
https://doi.org/10.1007/BF02941296. Moved from
`OpenConjectures/NumberTheory/AdditiveBasisSqrtAsymptotic`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.NumberTheory.AdditiveBasisSqrtAsymptoticWanted
