/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Moran
public import MathlibExt.Probability.OptionalStoppingUniformIntegrable
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace WantedExt.Biology.RegularGraphFixationWanted

open Finset Filter
open scoped Topology
open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation)

/-- A binary configuration records mutants by `true`; its mutant count is a natural number. -/
def mutantCount (N : ℕ) (s : Fin N → Bool) : ℕ :=
  ∑ i, if s i then 1 else 0

/-- The relative parameter of a mutant is `q`, and that of a wild type is `1`. -/
def typeWeight (N : ℕ) (q : ℝ) (s : Fin N → Bool) (i : Fin N) : ℝ :=
  if s i then q else 1

/-- The undirected positive-weight support, omitting diagonal weights from its edge set.
Diagonal weights remain allowed in the update matrices. -/
def supportGraph (N : ℕ) (w : Matrix (Fin N) (Fin N) ℝ)
    (hSym : ∀ i j, w i j = w j i) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ 0 < w i j
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [hSym j i] using h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- Bd updating: choose parent `i` proportional to birth parameter, then replace `j`
with a copy of `i` using the normalized outgoing weight. Entries sum all parent-target
pairs yielding the next configuration, including updates that leave it unchanged. -/
noncomputable def bdMatrix (N : ℕ) (w : Matrix (Fin N) (Fin N) ℝ) (r : ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℝ := by
  classical
  exact Matrix.of fun s s' => ∑ i, ∑ j,
    typeWeight N r s i / (∑ l, typeWeight N r s l) *
      (w i j / (∑ l, w i l)) * if Function.update s j (s i) = s' then 1 else 0

/-- Db updating: choose dying vertex `i` proportional to death parameter, then replace
it with a copy of `j` using the normalized weight in row `i`. The neighbour choice is
independent of birth parameters. Division is totalized outside the positive-row-sum domain. -/
noncomputable def dbMatrix (N : ℕ) (w : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℝ := by
  classical
  exact Matrix.of fun s s' => ∑ i, ∑ j,
    typeWeight N t s i / (∑ l, typeWeight N t s l) *
      (w i j / (∑ l, w i l)) * if Function.update s i (s j) = s' then 1 else 0

/-- **Bd and Db fixation on regular weighted graphs.** For `N ≥ 2`, nonnegative symmetric
weights with a positive common row sum and connected positive-weight support, the fixation
probability from any binary configuration with `n` mutants is
`(1 - r⁻¹ ^ n) / (1 - r⁻¹ ^ N)` for Bd when `r ≠ 1`, and
`(1 - t ^ n) / (1 - t ^ N)` for Db when `t ≠ 1`. The two nonneutral conditions are independent.
Db with death parameter `r⁻¹` agrees with Bd of birth parameter `r` and with the well-mixed
Moran fixation probability, including the neutral value `n / N` when `r = 1`.

Fixation is expressed as convergence of the probability of the all-mutant state after `k`
updates. This state is absorbing, so these are the probabilities of fixation by time `k`.
Configurations with no mutants or all mutants are included. Self-replacement is allowed.

Source: S. Yagoobi, N. Sharma and A. Traulsen, "Categorizing update mechanisms for
graph-structured metapopulations", Journal of the Royal Society Interface 20 (2023),
20220769, Appendix A.2, https://doi.org/10.1098/rsif.2022.0769. -/
public theorem_wanted tendsto_bd_db_fixation (N : ℕ) (hN : 2 ≤ N)
    (w : Matrix (Fin N) (Fin N) ℝ) (hNonneg : ∀ i j, 0 ≤ w i j)
    (hSym : ∀ i j, w i j = w j i) (α : ℝ) (hα : 0 < α)
    (hRegular : ∀ i, ∑ l, w i l = α)
    (hConnected : (supportGraph N w hSym).Connected)
    (r t : ℝ) (hr : 0 < r) (ht : 0 < t) (s : Fin N → Bool) :
    (r ≠ 1 → Tendsto (fun k : ℕ => (bdMatrix N w r ^ k) s (fun _ => true)) atTop
      (𝓝 ((1 - r⁻¹ ^ mutantCount N s) / (1 - r⁻¹ ^ N)))) ∧
    (t ≠ 1 → Tendsto (fun k : ℕ => (dbMatrix N w t ^ k) s (fun _ => true)) atTop
      (𝓝 ((1 - t ^ mutantCount N s) / (1 - t ^ N)))) ∧
    (Tendsto (fun k : ℕ => (bdMatrix N w r ^ k) s (fun _ => true)) atTop
      (𝓝 (moranFixation r N (mutantCount N s))) ∧
    Tendsto (fun k : ℕ => (dbMatrix N w r⁻¹ ^ k) s (fun _ => true)) atTop
      (𝓝 (moranFixation r N (mutantCount N s))))

end WantedExt.Biology.RegularGraphFixationWanted
