/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Borel law for breakpoint-graph cycles under random DCJs

Fragile breakage model (Alexeev and Alekseyev 2017). Genomes are those of
`WantedExt.Biology.ComputationalBiology.DCJDistanceWanted`: simple graphs on the extremities
`Fin (2n)` of `n` solid regions (region `g` has extremities `2g` and `2g + 1`) in which each
extremity lies in at most one adjacency. In the model all chromosomes are circular (a linear one is
circularised by one artificial adjacency), so the `n` solid regions are separated by `n` fragile
regions, the adjacencies, and each extremity lies in exactly one adjacency (`IsCircularGenome`).
A DCJ (`IsDCJ`) between circular genomes replaces two adjacencies `{x, y}`, `{u, v}` by
`{x, u}`, `{y, v}` or by `{x, v}`, `{y, u}`.

`Q_n` is obtained from `P_n` by `k` random DCJs, each choosing two adjacencies uniformly at random
and one of the two other ways of rejoining them. A DCJ scenario of length `k` (`DCJScenario`)
records the genomes `P = Q₀, Q₁, …, Q_k`. Each circular genome with `n` adjacencies has exactly
`n (n - 1)` DCJs to circular genomes, and distinct DCJs give distinct genomes, so the `k` random
DCJs give the uniform probability on the scenarios (`randomDCJs`); the source likewise counts the
`2^k C(n, 2)^k` transformations.

The breakpoint graph `G(P, Q)` has the adjacencies of `P` as black edges and those of `Q` as red
edges. Its alternating cycles are the components of `P ⊔ Q` (`IsCycleComponent`); an `ℓ`-cycle,
one with `ℓ` black edges, has `2ℓ` extremities, and `c_ℓ` (`numCyclesOfLength`) counts them.
Each step of a scenario operates on the four extremities of the two adjacencies it replaces
(`DCJScenario.OperatesOn`) and merges two cycles of the breakpoint graph
(`DCJScenario.IsMerging`), splits one cycle into two (`DCJScenario.IsSplitting`) or preserves the
cycle structure (`DCJScenario.IsPreserving`). A splitting step is `M`-splitting if it splits an
`m`-cycle into an `i`-cycle and an `(m - i)`-cycle with `i ≤ M`, and a preserving step is
`M`-preserving if it operates on an `m`-cycle with `m ≤ M` (`DCJScenario.numSplitting`,
`DCJScenario.numPreserving`).
An `ℓ`-cycle is produced entirely by `ℓ - 1` merging DCJs when exactly `ℓ - 1` steps operate on its
extremities and each of them operates on its extremities only (`DCJScenario.IsMergedCycle`), as in
the source's proper sets of black edges; `c̃_ℓ` (`DCJScenario.numMergedCycles`) counts these
cycles.

`borel_law_random_dcj` states, with `k = ⌊γ n / 2⌋` and `p_ℓ = e^{-γℓ} (γℓ)^{ℓ-1} / ℓ!`
(`borelWeight`), Theorem 1 (`ℓ c_ℓ / n = p_ℓ + O_p(n^{-1/2})`), Lemmas 1–3, the bound on
`c_ℓ - c̃_ℓ` used in the proof of Theorem 1, and the remark on the Borel distribution and the
parsimony phase. `O_p` is the source's: `X_n = O_p(a_n)` when for every `ε > 0` there is `C`
with `P(|X_n / a_n| > C) < ε` for all `n`. Lemma 3 is stated as its proof gives it: the proof
dominates each count by a binomial variable whose law tends to the Poisson law, so for every `j`
the limit superior of the probability that the count is at least `j` is at most the Poisson
probability of `[j, ∞)`. Domination by the Poisson law at a fixed `n` can fail: for `n = 3`,
`γ = 4` and `M = 1` (six DCJs), at least one step is `1`-splitting with probability
`7291 / 7776 > 0.93`, while a Poisson variable with mean `2` is positive with probability
`1 - e^{-2} < 0.87`. The DCJ distance in the parsimony statement is the one the DCJ distance
formula (`DCJDistanceWanted.dcj_distance`) provides.

Source: N. Alexeev and M. A. Alekseyev, "Estimation of the true evolutionary distance under the
fragile breakage model", BMC Genomics 18 (Suppl 4) (2017), 356, doi:10.1186/s12864-017-3733-3,
Theorem 1, Lemmas 1–3 and the remark that follows the proof of Theorem 1.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
import all WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.RandomDCJBorelLawWanted

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open MetaMathlibExt.Complexity.NPComplete.DCJMedian
open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
open scoped ENNReal

variable {N : ℕ}

/-- A genome on `N` solid regions all of whose chromosomes are circular: each extremity lies in
exactly one adjacency, so that the `N` adjacencies (the fragile regions) separate the `N` solid
regions. -/
def IsCircularGenome (G : SimpleGraph (Fin (2 * N))) : Prop :=
  IsGenome G ∧ ∀ v, ∃ w, G.Adj v w

/-- A DCJ scenario of length `k` from the genome `P`: circular genomes `P = Q₀, Q₁, …, Q_k`, each
obtained from the previous one by a DCJ (`IsDCJ`). A DCJ between circular genomes replaces two
adjacencies `{x, y}`, `{u, v}` by `{x, u}`, `{y, v}` or by `{x, v}`, `{y, u}`. -/
@[ext]
structure DCJScenario (P : SimpleGraph (Fin (2 * N))) (k : ℕ) where
  /-- The genome `Q_i` obtained after the first `i` DCJs. -/
  genome : Fin (k + 1) → SimpleGraph (Fin (2 * N))
  /-- The scenario starts from `P`. -/
  genome_zero : genome 0 = P
  /-- Every genome of the scenario is circular. -/
  isCircularGenome (i : Fin (k + 1)) : IsCircularGenome (genome i)
  /-- Each genome is obtained from the previous one by a DCJ. -/
  isDCJ (i : Fin k) : IsDCJ (genome i.castSucc) (genome i.succ)

namespace DCJScenario

variable {P : SimpleGraph (Fin (2 * N))} {k : ℕ}

instance : Finite (DCJScenario P k) :=
  Finite.of_injective DCJScenario.genome fun _ _ h => DCJScenario.ext h

/-- Every set of DCJ scenarios is an event. -/
instance : MeasurableSpace (DCJScenario P k) := ⊤

instance : DiscreteMeasurableSpace (DCJScenario P k) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

end DCJScenario

/-- `k` random DCJs from `P`: the uniform probability on the DCJ scenarios of length `k` from `P`.
For a circular `P` with `N ≥ 2` adjacencies, each genome of a scenario has exactly `N (N - 1)`
DCJs to circular genomes, one for each pair of adjacencies and each of the two other ways of
rejoining them, and distinct DCJs give distinct genomes; so this is the law of `k` successive DCJs,
each choosing two adjacencies and a way of rejoining them uniformly at random. (With no scenario,
as for `N = 1` and `k ≥ 1`, it is the zero measure.) -/
noncomputable abbrev randomDCJs (P : SimpleGraph (Fin (2 * N))) (k : ℕ) :
    Measure (DCJScenario P k) :=
  uniformOn Set.univ

/- The model is not vacuous: every `N` has a circular genome, and a circular genome with at least
two adjacencies has DCJ scenarios of every length, on which `randomDCJs` is then a probability
measure. -/

theorem exists_isCircularGenome (N : ℕ) : ∃ G : SimpleGraph (Fin (2 * N)), IsCircularGenome G := by
  refine ⟨SimpleGraph.fromRel fun a b : Fin (2 * N) => a.val / 2 = b.val / 2, ?_, fun v => ?_⟩
  · intro v x y hx hy
    simp only [SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff] at hx hy
    exact Fin.ext (by omega)
  · refine ⟨⟨if v.val % 2 = 0 then v.val + 1 else v.val - 1, ?_⟩, ?_⟩
    · have := v.isLt
      split_ifs <;> omega
    · simp only [SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
      split_ifs <;> omega

theorem IsCircularGenome.exists_isDCJ {G : SimpleGraph (Fin (2 * N))} (hG : IsCircularGenome G)
    (hN : 2 ≤ N) : ∃ H, IsCircularGenome H ∧ IsDCJ G H := by
  obtain ⟨hgen, hcov⟩ := hG
  obtain ⟨p⟩ : Nonempty (Fin (2 * N)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨q, hpq⟩ := hcov p
  obtain ⟨r, hrp, hrq⟩ : ∃ r : Fin (2 * N), r ≠ p ∧ r ≠ q := by
    by_contra! h
    have hsub : (Finset.univ : Finset (Fin (2 * N))) ⊆ {p, q} := by
      intro r _
      by_cases hr : r = p
      · simp [hr]
      · simp [h r hr]
    have h1 := Finset.card_le_card hsub
    have h2 : ({p, q} : Finset (Fin (2 * N))).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨s, hrs⟩ := hcov r
  have hsp : s ≠ p := by
    rintro rfl
    exact hrq (hgen s r q hrs.symm hpq)
  have hsq : s ≠ q := by
    rintro rfl
    exact hrp (hgen s r p hrs.symm hpq.symm)
  have hqp : q ≠ p := hpq.ne.symm
  have hsr : s ≠ r := hrs.ne.symm
  have key : ∀ a b, (G.deleteEdges {s(p, q), s(r, s)} ⊔ SimpleGraph.edge p r ⊔
      SimpleGraph.edge q s).Adj a b ↔
        (a = p ∧ b = r ∨ a = r ∧ b = p ∨ a = q ∧ b = s ∨ a = s ∧ b = q) ∨
          (G.Adj a b ∧ a ≠ p ∧ a ≠ q ∧ a ≠ r ∧ a ≠ s) := by
    intro a b
    simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.edge_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro ((⟨hab, hne⟩ | ⟨hab | hab, -⟩) | ⟨hab | hab, -⟩)
      · right
        refine ⟨hab, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
        · exact hne (Or.inl (Or.inl ⟨rfl, hgen _ _ _ hab hpq⟩))
        · exact hne (Or.inl (Or.inr ⟨rfl, hgen _ _ _ hab hpq.symm⟩))
        · exact hne (Or.inr (Or.inl ⟨rfl, hgen _ _ _ hab hrs⟩))
        · exact hne (Or.inr (Or.inr ⟨rfl, hgen _ _ _ hab hrs.symm⟩))
      all_goals tauto
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hab, hap, haq, har, has⟩)
      · exact Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hrp.symm⟩)
      · exact Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hrp⟩)
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hsq.symm⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hsq⟩
      · exact Or.inl (Or.inl ⟨hab, by tauto⟩)
  refine ⟨_, ⟨fun v x y hx hy => ?_, fun v => ?_⟩,
    Or.inr (Or.inr (Or.inr ⟨p, q, r, s, hpq, hrs, ?_, rfl⟩))⟩
  · rw [key] at hx hy
    rcases hx with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hx, h5, h6, h7, h8⟩ <;>
      rcases hy with (⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩) | ⟨hy, h1, h2, h3, h4⟩ <;>
      first
        | rfl
        | (exfalso; tauto)
        | exact hgen _ _ _ hx hy
  · by_cases hvp : v = p
    · exact ⟨r, (key _ _).2 (Or.inl (Or.inl ⟨hvp, rfl⟩))⟩
    by_cases hvr : v = r
    · exact ⟨p, (key _ _).2 (Or.inl (Or.inr (Or.inl ⟨hvr, rfl⟩)))⟩
    by_cases hvq : v = q
    · exact ⟨s, (key _ _).2 (Or.inl (Or.inr (Or.inr (Or.inl ⟨hvq, rfl⟩))))⟩
    by_cases hvs : v = s
    · exact ⟨q, (key _ _).2 (Or.inl (Or.inr (Or.inr (Or.inr ⟨hvs, rfl⟩))))⟩
    obtain ⟨w, hvw⟩ := hcov v
    exact ⟨w, (key _ _).2 (Or.inr ⟨hvw, hvp, hvq, hvr, hvs⟩)⟩
  · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
    exact ⟨fun h => absurd h.symm hrp, fun h => absurd h.symm hsp⟩

theorem DCJScenario.nonempty {P : SimpleGraph (Fin (2 * N))} (hP : IsCircularGenome P)
    (hN : 2 ≤ N) : ∀ k, Nonempty (DCJScenario P k)
  | 0 => ⟨⟨fun _ => P, rfl, fun _ => hP, fun i => i.elim0⟩⟩
  | k + 1 => by
    obtain ⟨ω⟩ := DCJScenario.nonempty hP hN k
    obtain ⟨H, hH, hdcj⟩ := (ω.isCircularGenome (Fin.last k)).exists_isDCJ hN
    refine ⟨⟨Fin.snoc (α := fun _ => SimpleGraph (Fin (2 * N))) ω.genome H, ?_, fun i => ?_,
      fun i => ?_⟩⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, ω.genome_zero]
    · induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hH
      | cast j => simpa only [Fin.snoc_castSucc] using ω.isCircularGenome j
    · induction i using Fin.lastCases with
      | last => simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc] using hdcj
      | cast j =>
        simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using ω.isDCJ j

theorem isProbabilityMeasure_randomDCJs {P : SimpleGraph (Fin (2 * N))}
    (hP : IsCircularGenome P) (hN : 2 ≤ N) (k : ℕ) : IsProbabilityMeasure (randomDCJs P k) :=
  have := DCJScenario.nonempty hP hN k
  inferInstance

/-- The number `c_ℓ` of `ℓ`-cycles of the breakpoint graph `G(A, B)`: the cycles of the adjacency
graph of `A` and `B` (`IsCycleComponent`) through `2ℓ` extremities. For genomes `A` and `B` these
are the alternating cycles with `ℓ` adjacencies of `A` (black edges) and `ℓ` adjacencies of `B`
(red edges). -/
noncomputable def numCyclesOfLength (A B : SimpleGraph (Fin (2 * N))) (ℓ : ℕ) : ℕ :=
  Nat.card {K : (A ⊔ B).ConnectedComponent // IsCycleComponent A B K ∧
    Nat.card {v // (A ⊔ B).connectedComponentMk v = K} = 2 * ℓ}

/-- `p_ℓ = e^{-γℓ} (γℓ)^{ℓ-1} / ℓ!`, with `ℓ - 1` truncated at `0`. For `0 < γ ≤ 1` and `ℓ ≥ 1`
this is the probability that the Borel distribution with parameter `γ` gives to `ℓ`. -/
noncomputable def borelWeight (γ : ℝ) (ℓ : ℕ) : ℝ :=
  Real.exp (-(γ * ℓ)) * (γ * ℓ) ^ (ℓ - 1) / ℓ.factorial

namespace DCJScenario

variable {P : SimpleGraph (Fin (2 * N))} {k : ℕ}

/-- Step `i` of the scenario `ω`, the DCJ from `Q_i` to `Q_{i+1}`, operates on the extremity `v`:
the adjacency of `v` in `Q_i` is not an adjacency of `Q_{i+1}`. A DCJ between circular genomes
operates on the four extremities of the two adjacencies it replaces. -/
def OperatesOn (ω : DCJScenario P k) (i : Fin k) (v : Fin (2 * N)) : Prop :=
  ∃ w, (ω.genome i.castSucc).Adj v w ∧ ¬ (ω.genome i.succ).Adj v w

/-- Step `i` of `ω` merges two cycles: the extremities it operates on do not lie in one cycle of
the breakpoint graph `G(P, Q_i)`. -/
def IsMerging (ω : DCJScenario P k) (i : Fin k) : Prop :=
  ∃ v w, ω.OperatesOn i v ∧ ω.OperatesOn i w ∧ ¬ (P ⊔ ω.genome i.castSucc).Reachable v w

/-- Step `i` of `ω` splits a cycle: the extremities it operates on lie in one cycle of the
breakpoint graph `G(P, Q_i)` but not in one cycle of `G(P, Q_{i+1})`. -/
def IsSplitting (ω : DCJScenario P k) (i : Fin k) : Prop :=
  (∀ v w, ω.OperatesOn i v → ω.OperatesOn i w → (P ⊔ ω.genome i.castSucc).Reachable v w) ∧
    ∃ v w, ω.OperatesOn i v ∧ ω.OperatesOn i w ∧ ¬ (P ⊔ ω.genome i.succ).Reachable v w

/-- Step `i` of `ω` preserves the cycle structure: the extremities it operates on lie in one cycle
of the breakpoint graph `G(P, Q_i)` and in one cycle of `G(P, Q_{i+1})`. -/
def IsPreserving (ω : DCJScenario P k) (i : Fin k) : Prop :=
  (∀ v w, ω.OperatesOn i v → ω.OperatesOn i w → (P ⊔ ω.genome i.castSucc).Reachable v w) ∧
    ∀ v w, ω.OperatesOn i v → ω.OperatesOn i w → (P ⊔ ω.genome i.succ).Reachable v w

/-- The number of `M`-splitting steps of `ω`: the splitting steps one of whose two new cycles has
at most `2M` extremities, that is, which split an `m`-cycle into an `i`-cycle and an
`(m - i)`-cycle with `i ≤ M`. -/
noncomputable def numSplitting (ω : DCJScenario P k) (M : ℕ) : ℕ :=
  Nat.card {i : Fin k // ω.IsSplitting i ∧ ∃ v, ω.OperatesOn i v ∧
    Nat.card {w // (P ⊔ ω.genome i.succ).Reachable v w} ≤ 2 * M}

/-- The number of `M`-preserving steps of `ω`: the preserving steps that operate on a cycle with
at most `2M` extremities, that is, on an `m`-cycle with `m ≤ M`. -/
noncomputable def numPreserving (ω : DCJScenario P k) (M : ℕ) : ℕ :=
  Nat.card {i : Fin k // ω.IsPreserving i ∧ ∃ v, ω.OperatesOn i v ∧
    Nat.card {w // (P ⊔ ω.genome i.castSucc).Reachable v w} ≤ 2 * M}

/-- The cycle `K` of the final breakpoint graph `G(P, Q_k)` is produced entirely by merging DCJs:
every step of `ω` that operates on an extremity of `K` operates on extremities of `K` only, and
there are `ℓ - 1` such steps, where `K` has `2ℓ` extremities. Starting from the `ℓ` trivial cycles
of `G(P, P)` on these extremities, each of these steps then merges two cycles. -/
def IsMergedCycle (ω : DCJScenario P k)
    (K : (P ⊔ ω.genome (Fin.last k)).ConnectedComponent) : Prop :=
  (∀ i v w, ω.OperatesOn i v → ω.OperatesOn i w →
      (P ⊔ ω.genome (Fin.last k)).connectedComponentMk v = K →
        (P ⊔ ω.genome (Fin.last k)).connectedComponentMk w = K) ∧
    2 * (Nat.card {i : Fin k // ∃ v, ω.OperatesOn i v ∧
        (P ⊔ ω.genome (Fin.last k)).connectedComponentMk v = K} + 1) =
      Nat.card {v // (P ⊔ ω.genome (Fin.last k)).connectedComponentMk v = K}

/-- The number `c̃_ℓ` of `ℓ`-cycles of the final breakpoint graph `G(P, Q_k)` that are produced
entirely by `ℓ - 1` merging DCJs (`IsMergedCycle`). -/
noncomputable def numMergedCycles (ω : DCJScenario P k) (ℓ : ℕ) : ℕ :=
  Nat.card {K : (P ⊔ ω.genome (Fin.last k)).ConnectedComponent //
    IsCycleComponent P (ω.genome (Fin.last k)) K ∧
      Nat.card {v // (P ⊔ ω.genome (Fin.last k)).connectedComponentMk v = K} = 2 * ℓ ∧
        ω.IsMergedCycle K}

end DCJScenario

/-- **Borel law for breakpoint-graph cycles under random DCJs** (Alexeev and Alekseyev 2017,
Theorem 1, Lemmas 1–3 and the remark after the proof of Theorem 1). Let `γ > 0`, for each `n` let
`P_n` be a circular genome with `n` adjacencies, let `k_n = ⌊γ n / 2⌋` and let `Q_n` be obtained
from `P_n` by `k_n` random DCJs (`randomDCJs`). Let `c_ℓ` be the number of `ℓ`-cycles of the
breakpoint graph `G(P_n, Q_n)`, `c̃_ℓ` the number of those produced entirely by `ℓ - 1` merging
DCJs, and `p_ℓ = e^{-γℓ} (γℓ)^{ℓ-1} / ℓ!` (`borelWeight`). Then:

* (Theorem 1) for every `ℓ ≥ 1`, `ℓ c_ℓ / n = p_ℓ + O_p(n^{-1/2})`: for every `ε > 0` there is
  `C` with `P(√n |ℓ c_ℓ / n - p_ℓ| > C) < ε` for all `n`;
* (Lemma 1) for every `ℓ ≥ 1`, `E c̃_ℓ = (n / ℓ) p_ℓ + O(1)` as `n → ∞`;
* (Lemma 2) for every `ℓ ≥ 1`, `Var c̃_ℓ = O(n)`;
* (Lemma 3) in every DCJ scenario from `P_n`, of any length, each step merges two cycles
  (`DCJScenario.IsMerging`, and the number of cycles of the breakpoint graph drops by one),
  splits one cycle into two (`DCJScenario.IsSplitting`, and the number rises by one) or preserves
  the cycle structure (`DCJScenario.IsPreserving`, and the cycles keep their extremities); and
  for every `M ≥ 1` and every `j`, the limit superior as `n → ∞` of the probability that at least
  `j` steps are `M`-splitting is at most the probability that a Poisson variable with mean
  `γ M / 2` is at least `j`, and likewise for `M`-preserving steps with mean `γ M² / 4`;
* in every DCJ scenario from `P_n`, of any length, `c_ℓ ≤ c̃_ℓ + 2 (s + t)`, where `s` and `t` are
  the numbers of `ℓ`-splitting and `ℓ`-preserving steps; and for every `ℓ ≥ 1`,
  `c_ℓ - c̃_ℓ = O_p(1)`: for every `ε > 0` there is `C` with `P(c_ℓ - c̃_ℓ > C) < ε` for all `n`;
* if `γ < 1`: the weights `p_ℓ`, `ℓ ≥ 1`, sum to `1` (the Borel distribution with parameter `γ`);
  for every `ℓ ≥ 1` the probability `E[ℓ c_ℓ / n]` that a uniformly random adjacency of `P_n` lies
  in an `ℓ`-cycle tends to `p_ℓ`; `1 - ∑_{ℓ ≥ 1} p_ℓ / ℓ = γ / 2`; and the DCJ distance `d` of
  `P_n` and `Q_n` is `k_n (1 + o_p(1))`: for every `ε > 0`, `P(|d - k_n| > ε k_n) → 0`. Here `d`
  is the distance that the DCJ distance formula (`DCJDistanceWanted.dcj_distance`), which the
  statement takes as a hypothesis, provides.

Source: N. Alexeev and M. A. Alekseyev, "Estimation of the true evolutionary distance under the
fragile breakage model", BMC Genomics 18 (Suppl 4) (2017), 356, Theorem 1, Lemmas 1–3 and the
remark that follows the proof of Theorem 1. -/
theorem_wanted borel_law_random_dcj (γ : ℝ) (hγ : 0 < γ)
    (P : (n : ℕ) → SimpleGraph (Fin (2 * n))) (hP : ∀ n, IsCircularGenome (P n)) :
    (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      randomDCJs (P n) ⌊γ * n / 2⌋₊ {ω | C < √(n : ℝ) *
        |ℓ * numCyclesOfLength (P n) (ω.genome (Fin.last _)) ℓ / n - borelWeight γ ℓ|} < ε) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ →
      (fun n : ℕ => ∫ ω, (ω.numMergedCycles ℓ : ℝ) ∂randomDCJs (P n) ⌊γ * n / 2⌋₊ -
        n / ℓ * borelWeight γ ℓ) =O[atTop] fun _ => (1 : ℝ)) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ →
      (fun n : ℕ => variance (fun ω => (ω.numMergedCycles ℓ : ℝ))
        (randomDCJs (P n) ⌊γ * n / 2⌋₊)) =O[atTop] fun n => (n : ℝ)) ∧
    (∀ (n k : ℕ) (ω : DCJScenario (P n) k) (i : Fin k),
      ω.IsMerging i ∧
          numCycles (P n) (ω.genome i.succ) + 1 = numCycles (P n) (ω.genome i.castSucc) ∨
        ω.IsSplitting i ∧
          numCycles (P n) (ω.genome i.succ) = numCycles (P n) (ω.genome i.castSucc) + 1 ∨
        ω.IsPreserving i ∧ ∀ v w,
          (P n ⊔ ω.genome i.succ).Reachable v w ↔ (P n ⊔ ω.genome i.castSucc).Reachable v w) ∧
    (∀ M : ℕ, 1 ≤ M → ∀ j : ℕ,
      limsup (fun n : ℕ => randomDCJs (P n) ⌊γ * n / 2⌋₊ {ω | j ≤ ω.numSplitting M}) atTop ≤
          poissonMeasure (γ * M / 2).toNNReal (Set.Ici j) ∧
        limsup (fun n : ℕ => randomDCJs (P n) ⌊γ * n / 2⌋₊ {ω | j ≤ ω.numPreserving M}) atTop ≤
          poissonMeasure (γ * M ^ 2 / 4).toNNReal (Set.Ici j)) ∧
    (∀ (n k ℓ : ℕ) (ω : DCJScenario (P n) k),
      numCyclesOfLength (P n) (ω.genome (Fin.last k)) ℓ ≤
        ω.numMergedCycles ℓ + 2 * (ω.numSplitting ℓ + ω.numPreserving ℓ)) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      randomDCJs (P n) ⌊γ * n / 2⌋₊ {ω | C <
        (numCyclesOfLength (P n) (ω.genome (Fin.last _)) ℓ : ℝ) - ω.numMergedCycles ℓ} < ε) ∧
    (γ < 1 →
      HasSum (fun ℓ : ℕ => borelWeight γ (ℓ + 1)) 1 ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → Tendsto (fun n : ℕ => ∫ ω,
          (ℓ * numCyclesOfLength (P n) (ω.genome (Fin.last _)) ℓ / n : ℝ)
            ∂randomDCJs (P n) ⌊γ * n / 2⌋₊) atTop (𝓝 (borelWeight γ ℓ))) ∧
      HasSum (fun ℓ : ℕ => borelWeight γ (ℓ + 1) / (ℓ + 1)) (1 - γ / 2) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => randomDCJs (P n) ⌊γ * n / 2⌋₊
        {ω | ε * ⌊γ * n / 2⌋₊ < |((Classical.choose (❰dcj_distance❱ (P n)
          (ω.genome (Fin.last _)) (hP n).1 (ω.isCircularGenome _).1) : ℕ) : ℝ) -
            ⌊γ * n / 2⌋₊|})
        atTop (𝓝 0))

end WantedExt.Biology.ComputationalBiology.RandomDCJBorelLawWanted
