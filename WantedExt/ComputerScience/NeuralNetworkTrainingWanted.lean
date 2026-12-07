/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Cslib.MachineLearning.NeuralNetworkTraining

noncomputable section

/-- A finite directed acyclic graph, its non-input activations, and an ordering of its outputs.
A topological numbering witnesses acyclicity without restricting the graph to layers. -/
structure Architecture where
  size : ℕ
  edges : Finset (Fin size × Fin size)
  rank : Fin size → ℕ
  acyclic : ∀ e ∈ edges, rank e.1 < rank e.2
  activation : {v : Fin size // ¬ ∀ u, (u, v) ∉ edges} → ℝ → ℝ
  outputCount : ℕ
  outputOrder : Fin outputCount ≃ {v : Fin size // ∀ u, (v, u) ∉ edges}

def IsInput (N : Architecture) (v : Fin N.size) : Prop :=
  ∀ u, (u, v) ∉ N.edges

def IsOutput (N : Architecture) (v : Fin N.size) : Prop :=
  ∀ u, (v, u) ∉ N.edges

def IsHidden (N : Architecture) (v : Fin N.size) : Prop :=
  ¬ IsInput N v ∧ ¬ IsOutput N v

abbrev Edge (N : Architecture) := {e // e ∈ N.edges}

abbrev NonInput (N : Architecture) := {v : Fin N.size // ¬ IsInput N v}

/-- Data has coordinates only on input and output neurons, including their overlap. -/
abbrev DataPoint (N : Architecture) :=
  {v : Fin N.size // IsInput N v ∨ IsOutput N v} → ℝ

abbrev Weights (N : Architecture) := Edge N → ℝ

abbrev Biases (N : Architecture) := NonInput N → ℝ

/-- Arithmetic expressions with rational constants and the four field operations. -/
inductive CostExpr (n : ℕ) where
  | constant : ℚ → CostExpr n
  | coordinate : Fin n → CostExpr n
  | add : CostExpr n → CostExpr n → CostExpr n
  | sub : CostExpr n → CostExpr n → CostExpr n
  | mul : CostExpr n → CostExpr n → CostExpr n
  | div : CostExpr n → CostExpr n → CostExpr n

def CostExpr.eval {n : ℕ} (e : CostExpr n) (x : Fin n → ℝ) : ℝ :=
  match e with
  | .constant q => q
  | .coordinate i => x i
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x
  | .div a b => a.eval x / b.eval x

/-- Definedness excludes zero denominators at every division node. -/
def CostExpr.Defined {n : ℕ} (e : CostExpr n) (x : Fin n → ℝ) : Prop :=
  match e with
  | .constant _ | .coordinate _ => True
  | .add a b | .sub a b | .mul a b => a.Defined x ∧ b.Defined x
  | .div a b => a.Defined x ∧ b.Defined x ∧ b.eval x ≠ 0

inductive Comparison where
  | eq
  | le
  | lt

def Comparison.Holds (r : Comparison) (x y : ℝ) : Prop :=
  match r with
  | .eq => x = y
  | .le => x ≤ y
  | .lt => x < y

/-- An instance of training with allowed activation class `τ`. The cost is defined on its
entire real domain, rather than using totalized division at a zero denominator. -/
structure TrainingInstance (τ : Set (ℝ → ℝ)) where
  architecture : Architecture
  allowed : ∀ v, architecture.activation v = id ∨ architecture.activation v ∈ τ
  activeEdges : Finset (Edge architecture)
  activeNeurons : Finset (Fin architecture.size)
  data : Finset (DataPoint architecture)
  rationalData : ∀ d ∈ data, ∀ v, ∃ q : ℚ, d v = (q : ℝ)
  cost : CostExpr (architecture.outputCount + architecture.outputCount)
  costDefined : ∀ x, cost.Defined x
  comparison : Comparison
  threshold : ℚ

/-- Neural values satisfy the input assignments and the feedforward recurrence. Summing
incoming edges is the predecessor sum because edges form a set of ordered pairs. -/
def Evaluates (N : Architecture) (w : Weights N) (b : Biases N)
    (d : DataPoint N) (g : Fin N.size → ℝ) : Prop := by
  classical
  exact
    (∀ v (h : IsInput N v), g v = d ⟨v, Or.inl h⟩) ∧
    ∀ v (h : ¬ IsInput N v),
      g v = N.activation ⟨v, h⟩
        (b ⟨v, h⟩ + ∑ e : Edge N, if e.val.2 = v then w e * g e.val.1 else 0)

/-- Computed outputs followed by target outputs, both in the fixed output order. -/
def OutputPair (N : Architecture) (d : DataPoint N) (g : Fin N.size → ℝ) :
    Fin (N.outputCount + N.outputCount) → ℝ :=
  Fin.append (fun i => g (N.outputOrder i).val)
    (fun i => d ⟨(N.outputOrder i).val, Or.inr (N.outputOrder i).property⟩)

/-- Inactive parameters are fixed, and the summed cost meets the chosen threshold. -/
def SatisfyingSolution {τ : Set (ℝ → ℝ)} (I : TrainingInstance τ)
    (w : Weights I.architecture) (b : Biases I.architecture) : Prop := by
  classical
  exact
    (∀ e, e ∉ I.activeEdges → w e = 1) ∧
    (∀ v, v.val ∉ I.activeNeurons → b v = 0) ∧
    ∃ g : DataPoint I.architecture → Fin I.architecture.size → ℝ,
      (∀ d ∈ I.data, Evaluates I.architecture w b d (g d)) ∧
      I.comparison.Holds
        (∑ d ∈ I.data, I.cost.eval (OutputPair I.architecture d (g d))) I.threshold

abbrev SingleTrainingInstance (f : ℝ → ℝ) := TrainingInstance {f}

abbrev StrictTrainingInstance (τ : Set (ℝ → ℝ)) :=
  {I : TrainingInstance τ // I.comparison = Comparison.lt}

/-- **The neural network training problem.** For a finite feedforward architecture whose
non-input activations are the identity or belong to `τ`, a training instance specifies active
edges and neurons, a finite set of rational input/output data, a total arithmetic-expression
cost on the two ordered output tuples, a comparison in `{=, ≤, <}`, and a rational threshold.
Its answer holds exactly when real weights and non-input biases exist with inactive weights
`1`, inactive biases `0`, and total cost satisfying that comparison. Neural values obey the
feedforward recurrence. Requiring `costDefined` on every real tuple makes division in the
arithmetic cost defined throughout the stated domain.

`NN_f`-TRAINING is this specification with `τ = {f}` and
`I : SingleTrainingInstance f`; `NN_τ`-TRAINING with only strict comparison is the same
specification applied to `I.val` for `I : StrictTrainingInstance τ`.

Source: Teemu Hankala, Miika Hannula, Juha Kontinen and Jonni Virtema,
“Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous
Functions”, AAAI 38(11) (2024), 12278–12285, Definitions 14–18 of arXiv:2305.11833v1,
https://arxiv.org/abs/2305.11833v1, https://doi.org/10.1609/aaai.v38i11.29118. -/
def_wanted nnTraining (τ : Set (ℝ → ℝ)) (I : TrainingInstance τ) :
    {answer : Prop // answer ↔
      ∃ (w : Weights I.architecture) (b : Biases I.architecture), SatisfyingSolution I w b}

end

end Cslib.MachineLearning.NeuralNetworkTraining
