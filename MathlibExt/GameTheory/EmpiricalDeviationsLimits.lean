/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Sequences

/-!
# Limits of approximate correlated and coarse correlated equilibria

For a finite game in cost form (players `ι`, finite strategy sets `S i`, costs `cost i s`), the
`ε`-coarse correlated equilibria (`NoRegretDynamics.IsCoarseCorrelatedEq`) and `ε`-correlated
equilibria (`CorrelatedEquilibrium.IsCorrelatedEq`) are cut out of the simplex of distributions
on profiles by finitely many inequalities that are continuous in the distribution and in `ε`.
Hence, along any nontrivial filter, limits of approximate equilibria whose errors vanish are
exact equilibria, and since the simplex is compact, every sequence of them has such a limit
along a subsequence. The limit need not be unique, and nothing here claims that the whole
sequence converges. For a constant error the first statement is the closedness of the set of
equilibria (`CorrelatedEquilibrium.isClosed_setOf_isCorrelatedEq`).

Applied to empirical distributions of play, this is the passage from finite-horizon regret
bounds to equilibria: if the fixed-deviation (respectively conditional) regrets of the `n`-th
history are at most `Tₙ εₙ` with `εₙ → 0`, every subsequential limit of the empirical
distributions is a coarse correlated (respectively correlated) equilibrium. This is one
direction of the Proposition in §3 of Hart and Mas-Colell (2000), for sequences of histories.

## Main results

* `NoRegretDynamics.tendsto_sum_mul`, `NoRegretDynamics.isDistribution_of_tendsto`,
  `NoRegretDynamics.mem_pi_Icc_of_isDistribution`: expectations are continuous in the law,
  limits of distributions are distributions, and distributions lie in the cube
  `[0, 1]^profiles`.
* `isCoarseCorrelatedEq_of_tendsto`, `isCorrelatedEq_of_tendsto`: along any nontrivial filter,
  limits of laws that are eventually `εₙ`-equilibria with `εₙ → e` are `e`-equilibria.
* `isCoarseCorrelatedEq_of_subseq_tendsto`, `isCorrelatedEq_of_subseq_tendsto`: along any
  convergent subsequence of `εₙ`-equilibria with `εₙ → 0`, the limit is an equilibrium.
* `exists_subseq_tendsto_isCoarseCorrelatedEq`, `exists_subseq_tendsto_isCorrelatedEq`: such a
  convergent subsequence exists.
* `isCoarseCorrelatedEq_of_subseq_empirical_tendsto`,
  `isCorrelatedEq_of_subseq_empirical_tendsto` and the `exists_subseq_empirical_tendsto_*`
  forms: the same for empirical distributions of histories whose fixed-deviation regrets
  `NoRegretDynamics.regret` (respectively conditional regrets
  `CorrelatedEquilibrium.condRegret`) are at most `Tₙ εₙ`.

## References

* S. Hart and A. Mas-Colell, "A simple adaptive procedure leading to correlated equilibrium",
  Econometrica 68(5) (2000), 1127–1150, §§2–3 (the set of correlated equilibria is closed and
  convex; the Proposition of §3 relates vanishing regrets to the distance of the empirical
  distributions from it).
* A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", Chapter 4 of
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, §4.4.
-/

@[expose] public section

namespace MathlibExt.GameTheory.NoRegretDynamics

open Finset Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]

/-- Expectations of a fixed function are continuous in the law. -/
theorem tendsto_sum_mul {α : Type*} {l : Filter α} {ψ : α → (∀ i, S i) → ℝ}
    {ψ₀ : (∀ i, S i) → ℝ} (hψ : Tendsto ψ l (𝓝 ψ₀)) (g : (∀ i, S i) → ℝ) :
    Tendsto (fun n => ∑ s, ψ n s * g s) l (𝓝 (∑ s, ψ₀ s * g s)) :=
  tendsto_finsetSum _ fun s _ => (tendsto_pi_nhds.1 hψ s).mul_const _

/-- Along a nontrivial filter, limits of laws that are eventually distributions are
distributions. -/
theorem isDistribution_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {ψ : α → (∀ i, S i) → ℝ} {ψ₀ : (∀ i, S i) → ℝ} (h : ∀ᶠ n in l, IsDistribution (ψ n))
    (hψ : Tendsto ψ l (𝓝 ψ₀)) : IsDistribution ψ₀ := by
  refine ⟨fun s => ge_of_tendsto (tendsto_pi_nhds.1 hψ s) (h.mono fun n hn => hn.1 s), ?_⟩
  have h1 : Tendsto (fun n => ∑ s, ψ n s) l (𝓝 (∑ s, ψ₀ s)) :=
    tendsto_finsetSum _ fun s _ => tendsto_pi_nhds.1 hψ s
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h.mono fun n hn => hn.2.symm))

/-- Distributions lie in the compact cube `[0, 1]^profiles`. -/
theorem mem_pi_Icc_of_isDistribution {ψ : (∀ i, S i) → ℝ} (hψ : IsDistribution ψ) :
    ψ ∈ Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := fun s _ =>
  ⟨hψ.1 s, hψ.2 ▸ single_le_sum (fun t _ => hψ.1 t) (mem_univ s)⟩

end MathlibExt.GameTheory.NoRegretDynamics

namespace MathlibExt.GameTheory.EmpiricalDeviations

open Finset Filter Topology
open MathlibExt.GameTheory.NoRegretDynamics (IsDistribution IsCoarseCorrelatedEq empirical regret
  isCoarseCorrelatedEq_empirical tendsto_sum_mul isDistribution_of_tendsto
  mem_pi_Icc_of_isDistribution)
open MathlibExt.GameTheory.CorrelatedEquilibrium (IsCorrelatedEq switchGain condRegret
  isCorrelatedEq_empirical_iff)

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*} [∀ i, DecidableEq (S i)]

/-! ### Limits of approximate equilibria -/

section Limits

variable [Fintype ι] [∀ i, Fintype (S i)]
variable {cost : ι → (∀ i, S i) → ℝ}

omit [∀ i, DecidableEq (S i)] in
/-- **Limits of approximate CCE.** Along a nontrivial filter, if `ψ n` is eventually an
`ε n`-CCE, `ψ n → ψ₀` and `ε n → e`, then `ψ₀` is an `e`-CCE. -/
theorem isCoarseCorrelatedEq_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {ψ : α → (∀ i, S i) → ℝ} {ψ₀ : (∀ i, S i) → ℝ} {ε : α → ℝ} {e : ℝ}
    (h : ∀ᶠ n in l, IsCoarseCorrelatedEq cost (ψ n) (ε n)) (hψ : Tendsto ψ l (𝓝 ψ₀))
    (hε : Tendsto ε l (𝓝 e)) : IsCoarseCorrelatedEq cost ψ₀ e :=
  ⟨isDistribution_of_tendsto (h.mono fun _ hn => hn.1) hψ, fun i a =>
    le_of_tendsto_of_tendsto (tendsto_sum_mul hψ (cost i))
      ((tendsto_sum_mul hψ fun s => cost i (Function.update s i a)).add hε)
      (h.mono fun _ hn => hn.2 i a)⟩

/-- **Limits of approximate CE.** Along a nontrivial filter, if `ψ n` is eventually an
`ε n`-correlated equilibrium, `ψ n → ψ₀` and `ε n → e`, then `ψ₀` is an `e`-correlated
equilibrium. -/
theorem isCorrelatedEq_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {ψ : α → (∀ i, S i) → ℝ} {ψ₀ : (∀ i, S i) → ℝ} {ε : α → ℝ} {e : ℝ}
    (h : ∀ᶠ n in l, IsCorrelatedEq cost (ψ n) (ε n)) (hψ : Tendsto ψ l (𝓝 ψ₀))
    (hε : Tendsto ε l (𝓝 e)) : IsCorrelatedEq cost ψ₀ e :=
  ⟨isDistribution_of_tendsto (h.mono fun _ hn => hn.1) hψ, fun i j k =>
    le_of_tendsto_of_tendsto (tendsto_sum_mul hψ (switchGain cost i j k)) hε
      (h.mono fun _ hn => hn.2 i j k)⟩

omit [∀ i, DecidableEq (S i)] in
/-- **Subsequence limits of vanishing-error CCE.** Along any convergent subsequence of
`ε n`-CCE with `ε n → 0`, the limit is a CCE. -/
theorem isCoarseCorrelatedEq_of_subseq_tendsto {ψ : ℕ → (∀ i, S i) → ℝ} {ε : ℕ → ℝ}
    (h : ∀ n, IsCoarseCorrelatedEq cost (ψ n) (ε n)) (hε : Tendsto ε atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ψ₀ : (∀ i, S i) → ℝ}
    (hlim : Tendsto (ψ ∘ φ) atTop (𝓝 ψ₀)) : IsCoarseCorrelatedEq cost ψ₀ 0 :=
  isCoarseCorrelatedEq_of_tendsto (Eventually.of_forall fun n => h (φ n)) hlim
    (hε.comp hφ.tendsto_atTop)

/-- **Subsequence limits of vanishing-error CE.** Along any convergent subsequence of
`ε n`-correlated equilibria with `ε n → 0`, the limit is a correlated equilibrium. -/
theorem isCorrelatedEq_of_subseq_tendsto {ψ : ℕ → (∀ i, S i) → ℝ} {ε : ℕ → ℝ}
    (h : ∀ n, IsCorrelatedEq cost (ψ n) (ε n)) (hε : Tendsto ε atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ψ₀ : (∀ i, S i) → ℝ}
    (hlim : Tendsto (ψ ∘ φ) atTop (𝓝 ψ₀)) : IsCorrelatedEq cost ψ₀ 0 :=
  isCorrelatedEq_of_tendsto (Eventually.of_forall fun n => h (φ n)) hlim
    (hε.comp hφ.tendsto_atTop)

omit [∀ i, DecidableEq (S i)] in
/-- **A sequence of vanishing-error CCE has a subsequence converging to a CCE.** -/
theorem exists_subseq_tendsto_isCoarseCorrelatedEq {ψ : ℕ → (∀ i, S i) → ℝ} {ε : ℕ → ℝ}
    (h : ∀ n, IsCoarseCorrelatedEq cost (ψ n) (ε n)) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (ψ₀ : (∀ i, S i) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (ψ ∘ φ) atTop (𝓝 ψ₀) ∧
      IsCoarseCorrelatedEq cost ψ₀ 0 := by
  obtain ⟨ψ₀, -, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq
    fun n => mem_pi_Icc_of_isDistribution (h n).1
  exact ⟨ψ₀, φ, hφ, hlim, isCoarseCorrelatedEq_of_subseq_tendsto h hε hφ hlim⟩

/-- **A sequence of vanishing-error CE has a subsequence converging to a CE.** -/
theorem exists_subseq_tendsto_isCorrelatedEq {ψ : ℕ → (∀ i, S i) → ℝ} {ε : ℕ → ℝ}
    (h : ∀ n, IsCorrelatedEq cost (ψ n) (ε n)) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (ψ₀ : (∀ i, S i) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (ψ ∘ φ) atTop (𝓝 ψ₀) ∧
      IsCorrelatedEq cost ψ₀ 0 := by
  obtain ⟨ψ₀, -, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq
    fun n => mem_pi_Icc_of_isDistribution (h n).1
  exact ⟨ψ₀, φ, hφ, hlim, isCorrelatedEq_of_subseq_tendsto h hε hφ hlim⟩

variable {T : ℕ → ℕ} [∀ n, NeZero (T n)] {play : ∀ n, Fin (T n) → ∀ i, S i} {ε : ℕ → ℝ}

/-- **No-regret histories: subsequential limits are CCE.** If after `T n` rounds of the `n`-th
history every fixed-deviation regret is at most `T n · ε n` and `ε n → 0`, every limit of a
convergent subsequence of the empirical distributions is a CCE. -/
theorem isCoarseCorrelatedEq_of_subseq_empirical_tendsto (hε : Tendsto ε atTop (𝓝 0))
    (hreg : ∀ n i a, regret cost (play n) i a ≤ T n * ε n)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ψ₀ : (∀ i, S i) → ℝ}
    (hlim : Tendsto (fun n => empirical (play (φ n))) atTop (𝓝 ψ₀)) :
    IsCoarseCorrelatedEq cost ψ₀ 0 :=
  isCoarseCorrelatedEq_of_subseq_tendsto (ψ := fun n => empirical (play n))
    (fun n => isCoarseCorrelatedEq_empirical (hreg n)) hε hφ hlim

/-- **No-conditional-regret histories: subsequential limits are CE.** If after `T n` rounds of
the `n`-th history every conditional regret is at most `T n · ε n` and `ε n → 0`, every limit of
a convergent subsequence of the empirical distributions is a correlated equilibrium. -/
theorem isCorrelatedEq_of_subseq_empirical_tendsto (hε : Tendsto ε atTop (𝓝 0))
    (hreg : ∀ n i (j k : S i), condRegret cost (play n) i j k ≤ T n * ε n)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ψ₀ : (∀ i, S i) → ℝ}
    (hlim : Tendsto (fun n => empirical (play (φ n))) atTop (𝓝 ψ₀)) :
    IsCorrelatedEq cost ψ₀ 0 :=
  isCorrelatedEq_of_subseq_tendsto (ψ := fun n => empirical (play n))
    (fun n => (isCorrelatedEq_empirical_iff (play n) (ε n)).2 (hreg n)) hε hφ hlim

/-- **No-regret histories have empirical distributions accumulating at a CCE.** -/
theorem exists_subseq_empirical_tendsto_isCoarseCorrelatedEq (hε : Tendsto ε atTop (𝓝 0))
    (hreg : ∀ n i a, regret cost (play n) i a ≤ T n * ε n) :
    ∃ (ψ₀ : (∀ i, S i) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => empirical (play (φ n))) atTop (𝓝 ψ₀) ∧
      IsCoarseCorrelatedEq cost ψ₀ 0 :=
  exists_subseq_tendsto_isCoarseCorrelatedEq (ψ := fun n => empirical (play n))
    (fun n => isCoarseCorrelatedEq_empirical (hreg n)) hε

/-- **No-conditional-regret histories have empirical distributions accumulating at a CE.** -/
theorem exists_subseq_empirical_tendsto_isCorrelatedEq (hε : Tendsto ε atTop (𝓝 0))
    (hreg : ∀ n i (j k : S i), condRegret cost (play n) i j k ≤ T n * ε n) :
    ∃ (ψ₀ : (∀ i, S i) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => empirical (play (φ n))) atTop (𝓝 ψ₀) ∧
      IsCorrelatedEq cost ψ₀ 0 :=
  exists_subseq_tendsto_isCorrelatedEq (ψ := fun n => empirical (play n))
    (fun n => (isCorrelatedEq_empirical_iff (play n) (ε n)).2 (hreg n)) hε

end Limits

end MathlibExt.GameTheory.EmpiricalDeviations
