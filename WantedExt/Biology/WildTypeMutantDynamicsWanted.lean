/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! # Wild-type and mutant dynamics under mutagenesis -/

@[expose] public section

namespace WantedExt.Biology.WildTypeMutantDynamicsWanted

/-- **Mutagenesis operator.** Constant replication and clearance dynamics without back mutation,
with fidelity `q = 1 - u`: the linear map
`(x, y) ↦ (x (b q^{m+n} - a), x b q^m (1 - q^n) + y (b q^m - a))`, with matrix
`[[b q^{m+n} - a, 0], [b q^m (1 - q^n), b q^m - a]]`. The coordinates are wild-type and mutant
abundances, respectively. -/
def mutagenesisOperator (a b u : ℝ) (m n : ℕ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  let q := 1 - u
  ((b * q ^ (m + n) - a) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((b * q ^ m * (1 - q ^ n)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (b * q ^ m - a) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- **Mutagenesis trajectory.** The unique global solution `z : ℝ → ℝ × ℝ` of the initial-value
problem `z' = A z`, `z(0) = (1, 0)`, with `A` the mutagenesis operator: one wild type and no
mutants at time `0`. It is supplied by global existence and uniqueness for homogeneous linear
ODEs. -/
noncomputable def mutagenesisTrajectory (a b u : ℝ) (m n : ℕ) : ℝ → ℝ × ℝ :=
  Classical.choose
    (ODE.existsUnique_hasDerivAt_eq_continuousLinearMap
      (fun _ => mutagenesisOperator a b u m n) 0 (1, 0) continuous_const).exists

/-- With constant replication rate `b`, clearance rate `a`, and per-base fidelity `q = 1 - u`,
ignoring back mutation, let `m` count positions whose mutation is lethal and `n` count further
positions whose mutation produces the mutant of interest. Starting from `x(0) = 1`, `y(0) = 0`,
the wild-type and mutant populations satisfy the coupled equations below, and their sum
`v = x + y` satisfies the closed total-virus equation. At every nonnegative time `T`, the total
and wild-type populations are the stated exponentials, and the mutant population is their
difference. The algebraic statement allows arbitrary real `a`, `b`, and `u`; in particular it
includes the biological range `a ≥ 0`, `b ≥ 0`, and `0 ≤ u ≤ 1`.

Source: G. Lobinska, Y. Pilpel, M. A. Nowak, "Evolutionary safety of lethal mutagenesis driven
by antiviral treatment", PLoS Biology 21 (2023), e3002214, equations (23A)–(23C) and
(25A)–(25C), https://doi.org/10.1371/journal.pbio.3002214. -/
public theorem_wanted wildType_mutant_dynamics (a b u : ℝ) (m n : ℕ) :
    let q := 1 - u
    let x := fun t => (mutagenesisTrajectory a b u m n t).1
    let y := fun t => (mutagenesisTrajectory a b u m n t).2
    let v := fun t => x t + y t
    x 0 = 1 ∧ y 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt x (x t * (b * q ^ (m + n) - a)) t ∧
        HasDerivAt y (x t * b * q ^ m * (1 - q ^ n) + y t * (b * q ^ m - a)) t ∧
        HasDerivAt v (v t * (b * q ^ m - a)) t) ∧
      (∀ T : ℝ, 0 ≤ T →
        v T = Real.exp ((b * q ^ m - a) * T) ∧
        x T = Real.exp ((b * q ^ (m + n) - a) * T) ∧
        y T = Real.exp ((b * q ^ m - a) * T) - Real.exp ((b * q ^ (m + n) - a) * T))

end WantedExt.Biology.WildTypeMutantDynamicsWanted
