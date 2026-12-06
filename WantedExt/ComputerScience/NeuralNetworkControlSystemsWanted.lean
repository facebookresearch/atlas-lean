/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Backpropagation
public import Mathlib.Logic.Function.Iterate

/-!
# Neural-network control systems

Finite rational neural controllers, real-state feedback, and polyhedral reachability.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.NeuralNetworkControlSystems

open Cslib.MachineLearning.Backpropagation

/-- The two permitted neuron activations. -/
inductive Activation where
  | identity
  | relu

noncomputable def Activation.eval : Activation → ℝ → ℝ
  | .identity, y => y
  | .relu, y => max y 0

/-- Finite rational data for a neuron with real inputs. -/
structure Neuron (m : ℕ) where
  weights : Fin m → ℚ
  bias : ℚ
  activation : Activation

noncomputable def Neuron.eval {m : ℕ} (ν : Neuron m)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ν.activation.eval ((∑ i, (ν.weights i : ℝ) * x i) + (ν.bias : ℝ))

/-- An ordered finite family of neurons sharing an input dimension. -/
abbrev Layer (m n : ℕ) := Fin n → Neuron m

noncomputable def Layer.eval {m n : ℕ} (L : Layer m n)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => (L j).eval x

/-- A finite sequence of layers with compatible dimensions. -/
structure DNN where
  depth : ℕ
  widths : Fin (depth + 1) → ℕ
  layers : (k : Fin depth) →
    Layer (widths ⟨k.val, by omega⟩) (widths ⟨k.val + 1, by omega⟩)

/-- Extend the finite width sequence by its final width. -/
def DNN.widthAt (N : DNN) (k : ℕ) : ℕ :=
  N.widths ⟨min k N.depth, by omega⟩

/-- Extend the given layers to a feedforward network; only the first `depth` are used. -/
noncomputable def DNN.toNet (N : DNN) : Net N.widthAt where
  layer k := if h : k < N.depth then by
      simpa [DNN.widthAt, Nat.min_eq_left (Nat.le_of_lt h),
        Nat.min_eq_left (show k + 1 ≤ N.depth by omega)] using
        (Layer.eval (N.layers ⟨k, h⟩))
    else fun _ => 0

abbrev DNN.inputDim (N : DNN) := N.widthAt 0
abbrev DNN.outputDim (N : DNN) := N.widthAt N.depth

noncomputable def DNN.eval (N : DNN)
    (x : EuclideanSpace ℝ (Fin N.inputDim)) :
    EuclideanSpace ℝ (Fin N.outputDim) :=
  N.toNet.forward N.depth x

/-- Every layer except the last is hidden. -/
def DNN.IsHidden (N : DNN) (k : Fin N.depth) : Prop := k.val + 1 < N.depth

/-- An arbitrary plant and a finite rational neural controller. -/
structure NNCS where
  controller : DNN
  plant : EuclideanSpace ℝ (Fin (controller.inputDim + controller.outputDim)) →
    EuclideanSpace ℝ (Fin controller.inputDim)

/-- Compute control from the current state, then update the plant. -/
noncomputable def NNCS.step (S : NNCS)
    (x : EuclideanSpace ℝ (Fin S.controller.inputDim)) :
    EuclideanSpace ℝ (Fin S.controller.inputDim) :=
  S.plant (WithLp.toLp 2 (Fin.addCases (fun i => x i)
    (fun j => S.controller.eval x j)))

/-- Rational data for a non-strict half-space of real states. -/
structure RationalHalfspace (n : ℕ) where
  normal : Fin n → ℚ
  bound : ℚ

def RationalHalfspace.carrier {n : ℕ} (H : RationalHalfspace n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∑ i, (H.normal i : ℝ) * x i) ≤ (H.bound : ℝ)}

/-- A finite presentation of a polyhedron; the empty list denotes the whole space. -/
abbrev RationalPolyhedron (n : ℕ) := List (RationalHalfspace n)

def RationalPolyhedron.carrier {n : ℕ} (P : RationalPolyhedron n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ H ∈ P, x ∈ H.carrier}

/-- **Reachability for neural-network control systems.** The requested predicate holds exactly
when some real initial state in the rational polyhedron `X₀` reaches the rational target
polyhedron `T` after a natural number of feedback iterations. Zero iterations are permitted,
so initial-target overlap is a yes-instance. Neurons have rational weights and biases and
identity or ReLU activation; the controller evaluates its finite compatible layers using
`Net.forward`. No differentiability hypothesis is imposed. Plants are arbitrary maps in this
semantic definition; algorithmic inputs additionally require a fixed finite presentation of
the plant. Network and polyhedron data are finite. The special plant `f(x,u) = u`, when the
state and control dimensions agree, is included.

Source: Christian Schilling and Martin Zimmermann, *The Reachability Problem for
Neural-Network Control Systems*, Definitions 1–2 and Problem 1, §2,
[arXiv:2407.04988v2](https://arxiv.org/abs/2407.04988v2),
[doi:10.1007/978-3-031-73741-1_27](https://doi.org/10.1007/978-3-031-73741-1_27). -/
def_wanted neural_network_control_system_reachability :
    { reaches : (S : NNCS) → RationalPolyhedron S.controller.inputDim →
        RationalPolyhedron S.controller.inputDim → Prop //
      ∀ (S : NNCS) (X₀ T : RationalPolyhedron S.controller.inputDim),
        reaches S X₀ T ↔ ∃ x₀ : EuclideanSpace ℝ (Fin S.controller.inputDim),
          x₀ ∈ X₀.carrier ∧ ∃ k : ℕ, (S.step^[k]) x₀ ∈ T.carrier }

end Cslib.MachineLearning.NeuralNetworkControlSystems
