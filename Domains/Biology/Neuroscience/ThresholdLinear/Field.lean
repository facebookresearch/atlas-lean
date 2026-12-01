/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Matrix.Basic

/-!
# Threshold-linear population dynamics

A row of the interaction matrix collects inputs **to** a population; its columns are
presynaptic populations. A constant external input is added before rectification. Time is
measured in units of the common decay time. No delay or refractory factor is present.

Source: Zang, Liu, Helson and Kumar (2024), equation (1) and Theorem 1,
<https://doi.org/10.7554/eLife.88777>.
-/

@[expose] public section

open Set Filter Topology

namespace Domains.Biology.Neuroscience.ThresholdLinear

variable {V : Type*} [Fintype V]

/-- The input to neuron `i` in the threshold-linear model: rectify the entire weighted
presynaptic sum plus its constant real external input. The weights may have either sign. -/
noncomputable def drive (W : Matrix V V ℝ) (b x : V → ℝ) (i : V) : ℝ :=
  max 0 ((∑ j, W i j * x j) + b i)

/-- The instantaneous rate of change in the threshold-linear model with constant real bias,
unit leak and no delays. The state and weights are real and need not be nonnegative. -/
noncomputable def field (W : Matrix V V ℝ) (b x : V → ℝ) (i : V) : ℝ :=
  -x i + drive W b x i

/-- A forward trajectory of the actual unit-leak threshold-linear rate equations with constant
real bias. At zero the derivative is one-sided; the curve's negative-time values are irrelevant. -/
def IsSolution (W : Matrix V V ℝ) (b : V → ℝ) (x : ℝ → V → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), ∀ i, HasDerivWithinAt (fun s => x s i) (field W b (x t) i) (Ici 0) t

/-- The physical weights on a directed graph. An edge `j → i` has magnitude `w i j` and
sign determined by its **source** `j`: negative for inhibitory and positive for excitatory.
Nonedges carry zero. Physical edge magnitudes are strictly positive; the formula itself
also makes sense without this restriction. -/
noncomputable def signedWeights (G : Digraph V) (inhibitory : V → Bool) (w : Matrix V V ℝ) :
    Matrix V V ℝ := by
  classical
  exact fun i j => if G.Adj j i then (if inhibitory j then -w i j else w i j) else 0

/-- Global asymptotic stability of a threshold-linear equilibrium for constant bias:
it is a zero of the field, it is Lyapunov stable in the finite product's sup metric, and
every forward solution from every real initial state tends to it. -/
def GloballyStableEquilibrium (W : Matrix V V ℝ) (b e : V → ℝ) : Prop :=
  field W b e = 0 ∧
  (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x, IsSolution W b x → dist (x 0) e < δ →
    ∀ t ≥ (0 : ℝ), dist (x t) e < ε) ∧
  ∀ x, IsSolution W b x → Tendsto x atTop (𝓝 e)

/-- Every equilibrium of a finite unit-leak threshold-linear network has nonnegative rates,
for any real interaction matrix and constant real bias, with no acyclicity assumption. -/
theorem nonnegative_of_equilibrium {W : Matrix V V ℝ} {b e : V → ℝ}
    (h : field W b e = 0) : 0 ≤ e := by
  intro i
  change 0 ≤ e i
  have hi : -e i + drive W b e i = 0 := congrFun h i
  have hn : 0 ≤ drive W b e i := le_max_left _ _
  linarith

end Domains.Biology.Neuroscience.ThresholdLinear
