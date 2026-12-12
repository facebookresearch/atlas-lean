/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Reduced splitting trees are coalescent point processes

Lambert considers a binary branching process begun from one particle at time `0`. At calendar time
`t`, every particle gives birth independently to one daughter at rate `λ t`, and a particle of age
`x` dies independently at rate `μ t x`. The process is stopped at `T > 0` and conditioned to have
at least one particle alive. Its reduced plane tree spans those particles.

A coalescent point process (CPP) of height `T` is encoded here by its number `N` of tips and an
infinite sequence `H` of potential node depths. The first `N - 1` depths lie below `T`; the next one
is larger than `T`. The depths are positive i.i.d. random variables. If
`F(t) = 1 / P(H₀ > t)`, their density is `F'(t) / F(t)²`, and `N` has the shifted geometric law.
For an oriented tree with node depths `x₁, …, xₙ₋₁`, its likelihood is
`∏ᵢ f(xᵢ) / F(T)` (`orientedTreeLikelihood`).

The source's Theorem 1 identifies the reduced splitting tree with this CPP and characterizes `F`
as the unique solution of its integro-differential equation. The statement also records the
constant-rate specialization and its node-depth density.

Source: A. Lambert, *The coalescent of a sample from a binary branching process*, Theoretical
Population Biology 122 (2018), 30–35, doi:10.1016/j.tpb.2018.04.005. Numbering of the preprint,
titled *The genealogy of a sample from a binary branching process*, arXiv:1710.02220v1:
Introduction (properties `(⋆)`), “Coalescent point processes”, equations (1)–(5), and Theorem 1.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WantedExt.Biology.PopulationGenetics.ReducedSplittingTreeCPPWanted

/-- A reduced oriented genealogy: its number of extant tips and an infinite sequence of potential
consecutive node depths. If there are `N` tips, entries `0, …, N - 2` are the node depths in the
tree, and entry `N - 1` is the first depth beyond the observation height. -/
abbrev Genealogy := ℕ × (ℕ → ℝ)

/-- The density at time `s` of the death time of a particle born at time `t`,
`g(t,s) = μ(s,s-t) exp(-∫_t^s μ(u,u-t) du)` (equation (2)). -/
noncomputable def deathTimeDensity (deathRate : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  deathRate s (s - t) * Real.exp (-∫ u in t..s, deathRate u (u - t))

/-- The inverse tail `F(t) = 1 / P(H > t)` of a positive node depth. -/
noncomputable def inverseTail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H : Ω → ℝ) (t : ℝ) : ℝ :=
  1 / P.real {ω | t < H ω}

/-- The node-depth density associated with an inverse tail: `f = F' / F²`. -/
noncomputable def nodeDepthDensity (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv F t / F t ^ 2

/-- The likelihood `∏ᵢ f(xᵢ) / F(T)` of an oriented ultrametric tree of height `T` with `n` tips
and its `n - 1` consecutive node depths (equation (1), where the oriented-tree constant is `1`). -/
noncomputable def orientedTreeLikelihood {n : ℕ} (F : ℝ → ℝ) (T : ℝ)
    (x : Fin (n - 1) → ℝ) : ℝ :=
  (∏ i, nodeDepthDensity F (x i)) / F T

/-- The integro-differential equation of Theorem 1, including `F(0) = 1` (equation (3)). -/
def SatisfiesInverseTailEquation (T : ℝ) (birthRate : ℝ → ℝ)
    (deathRate : ℝ → ℝ → ℝ) (F : ℝ → ℝ) : Prop :=
  F 0 = 1 ∧
    ∀ t, 0 ≤ t →
      HasDerivAt F
        (birthRate (T - t) *
          (F t - ∫ s in 0..t, F s * deathTimeDensity deathRate (T - t) (T - s))) t

/-- The inverse tail is the unique solution of the equation of Theorem 1. -/
def IsUniqueInverseTail (T : ℝ) (birthRate : ℝ → ℝ)
    (deathRate : ℝ → ℝ → ℝ) (F : ℝ → ℝ) : Prop :=
  SatisfiesInverseTailEquation T birthRate deathRate F ∧
    ∀ G, SatisfiesInverseTailEquation T birthRate deathRate G → G = F

/-- The classical inverse tail of the constant-rate birth–death process (equation (4)). -/
noncomputable def constantRateInverseTail (birth death t : ℝ) : ℝ :=
  if birth = death then 1 + birth * t
  else 1 + birth / (birth - death) * (Real.exp ((birth - death) * t) - 1)

/-- The classical node-depth density of the constant-rate birth–death process (equation (5)),
with the critical case given by its continuous limit. -/
noncomputable def constantRateNodeDepthDensity (birth death t : ℝ) : ℝ :=
  if birth = death then birth / (1 + birth * t) ^ 2
  else birth * (birth - death) ^ 2 * Real.exp (-(birth - death) * t) /
    (birth - death * Real.exp (-(birth - death) * t)) ^ 2

/-- The law of the reduced oriented tree of the time- and age-inhomogeneous binary branching
process: start from one particle at time `0`; particles independently give birth to one daughter at
rate `birthRate t` and die at rate `deathRate t x` at calendar time `t` and age `x`; stop at `T > 0`
and condition on at least one particle alive. Theorem `reducedSplittingTree_isCPP` characterizes
this law. -/
public def_wanted reducedSplittingTreeLaw (T : ℝ) (hT : 0 < T)
    (birthRate : ℝ → ℝ) (deathRate : ℝ → ℝ → ℝ)
    (hbirth_nonneg : ∀ t, 0 ≤ birthRate t)
    (hdeath_nonneg : ∀ t x, 0 ≤ x → 0 ≤ deathRate t x)
    (hbirth_integrable : ∀ a b, IntervalIntegrable birthRate volume a b)
    (hdeath_integrable : ∀ t a b,
      IntervalIntegrable (fun u => deathRate u (u - t)) volume a b) : Measure Genealogy

/-- **Reduced splitting trees are coalescent point processes** (Lambert 2018, Theorem 1 and
equations (1)–(5)). Let a binary branching process start from one particle at time `0`; at calendar
time `t`, each particle independently gives birth to one daughter at rate `birthRate t`, and a
particle of age `x` independently dies at rate `deathRate t x`. Stop at `T > 0` and condition on at
least one particle alive. The law of the reduced plane tree is a CPP: its potential node depths are
positive i.i.d. variables, stopped at the first value larger than `T`; its tip count is shifted
geometric; and its inverse tail is the unique solution of equation (3). The source assumes the
rates are nonnegative and locally integrable, as required to define the inhomogeneous event clocks.
The last two clauses record equations (4)–(5) when both rates are constant. -/
public theorem_wanted reducedSplittingTree_isCPP (T : ℝ) (hT : 0 < T)
    (birthRate : ℝ → ℝ) (deathRate : ℝ → ℝ → ℝ)
    (hbirth_nonneg : ∀ t, 0 ≤ birthRate t)
    (hdeath_nonneg : ∀ t x, 0 ≤ x → 0 ≤ deathRate t x)
    (hbirth_integrable : ∀ a b, IntervalIntegrable birthRate volume a b)
    (hdeath_integrable : ∀ t a b,
      IntervalIntegrable (fun u => deathRate u (u - t)) volume a b) :
    let P := ❰reducedSplittingTreeLaw❱ T hT birthRate deathRate hbirth_nonneg hdeath_nonneg
      hbirth_integrable hdeath_integrable
    IsProbabilityMeasure P ∧
      ∃ F : ℝ → ℝ,
        Measurable (fun z : Genealogy => z.1) ∧
        (∀ i, Measurable fun z : Genealogy => z.2 i) ∧
        iIndepFun (fun (i : ℕ) (z : Genealogy) => z.2 i) P ∧
        (∀ i, IdentDistrib (fun z : Genealogy => z.2 i) (fun z => z.2 0) P P) ∧
        (∀ i, ∀ᵐ z ∂P, 0 < z.2 i) ∧
        (∀ᵐ z ∂P,
          1 ≤ z.1 ∧ T < z.2 (z.1 - 1) ∧ ∀ i < z.1 - 1, z.2 i < T) ∧
        (∀ t, 0 ≤ t → F t = inverseTail P (fun z : Genealogy => z.2 0) t) ∧
        IsUniqueInverseTail T birthRate deathRate F ∧
        (∀ i, HasLaw (fun z : Genealogy => z.2 i)
          (volume.withDensity fun t =>
            if 0 < t then ENNReal.ofReal (nodeDepthDensity F t) else 0) P) ∧
        (let a := P.real {z : Genealogy | z.2 0 < T}
          ∀ n, 1 ≤ n → P.real {z : Genealogy | z.1 = n} = (1 - a) * a ^ (n - 1)) ∧
        (∀ birth death,
          (∀ t, birthRate t = birth) → (∀ t x, deathRate t x = death) →
          ∀ t, 0 ≤ t →
            F t = constantRateInverseTail birth death t ∧
              nodeDepthDensity F t = constantRateNodeDepthDensity birth death t)

end WantedExt.Biology.PopulationGenetics.ReducedSplittingTreeCPPWanted
