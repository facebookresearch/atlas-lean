/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NeuralNetworks.PolynomialNeuralNetworks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Tests for polynomial neural networks

The private networks `MathlibExtTest.ComputerScience.PolynomialNeuralNetworks.affine`,
`MathlibExtTest.ComputerScience.PolynomialNeuralNetworks.pooling`, and
`MathlibExtTest.ComputerScience.PolynomialNeuralNetworks.activation` test nonzero integer
weights and bias, a two-input pooling window, and square activation.
`MathlibExtTest.ComputerScience.PolynomialNeuralNetworks.block` combines the affine and
pooling layers. `MathlibExtTest.ComputerScience.PolynomialNeuralNetworks.outputActivation`
and `MathlibExtTest.ComputerScience.PolynomialNeuralNetworks.network` place that square-free
block between square layers.

The examples derive explicit all-input polynomial identities with degree bounds one, two,
and four, and verify the block's affine representation and replacement in the full network
using `Cslib.MachineLearning.CryptoNets.exists_polynomials_totalDegree_le_and_weightedSum`.
-/

@[expose] public section

namespace MathlibExtTest.ComputerScience.PolynomialNeuralNetworks

open Cslib.MachineLearning.CryptoNets

private def affine : PolyNet 2 2 :=
  .cons (.weightedSum (fun j i => if j = i then 2 else -1) (fun _ => 3)) .nil

private def pooling : PolyNet 2 1 :=
  .cons (.pool (fun _ => Finset.univ)) .nil

private def activation : PolyNet 2 2 := .cons .square .nil

private def block : PolyNet 2 1 := affine.append pooling

private def outputActivation : PolyNet 1 1 := .cons .square .nil

private def network : PolyNet 2 1 := activation.append (block.append outputActivation)

example : ∃ p : MvPolynomial (Fin 2) ℤ,
    (∀ x : Fin 2 → ℤ, MvPolynomial.eval x p = 2 * x 0 - x 1 + 3) ∧
    p.totalDegree ≤ 1 := by
  obtain ⟨p, hp, hd⟩ := (exists_polynomials_totalDegree_le_and_weightedSum affine).1
  refine ⟨p 0, ?_, ?_⟩
  · intro x
    rw [hp]
    simp [affine, PolyNet.eval, PolyLayer.eval, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simpa [affine, PolyNet.squares, PolyLayer.squares] using hd 0

example : ∃ p : MvPolynomial (Fin 2) ℤ,
    (∀ x : Fin 2 → ℤ, MvPolynomial.eval x p = x 0 + x 1) ∧
    p.totalDegree ≤ 1 := by
  obtain ⟨p, hp, hd⟩ := (exists_polynomials_totalDegree_le_and_weightedSum pooling).1
  refine ⟨p 0, ?_, ?_⟩
  · intro x
    simpa [pooling, PolyNet.eval, PolyLayer.eval, Fin.sum_univ_two] using hp x 0
  · simpa [pooling, PolyNet.squares, PolyLayer.squares] using hd 0

example : ∃ p : MvPolynomial (Fin 2) ℤ,
    (∀ x : Fin 2 → ℤ, MvPolynomial.eval x p = x 1 * x 1) ∧
    p.totalDegree ≤ 2 := by
  obtain ⟨p, hp, hd⟩ := (exists_polynomials_totalDegree_le_and_weightedSum activation).1
  refine ⟨p 1, ?_, ?_⟩
  · intro x
    simpa [activation, PolyNet.eval, PolyLayer.eval] using hp x 1
  · simpa [activation, PolyNet.squares, PolyLayer.squares] using hd 1

example : ∃ p : MvPolynomial (Fin 2) ℤ,
    (∀ x : Fin 2 → ℤ, MvPolynomial.eval x p =
      (x 0 * x 0 + x 1 * x 1 + 6) * (x 0 * x 0 + x 1 * x 1 + 6)) ∧
    p.totalDegree ≤ 4 := by
  obtain ⟨p, hp, hd⟩ := (exists_polynomials_totalDegree_le_and_weightedSum network).1
  refine ⟨p 0, ?_, ?_⟩
  · intro x
    rw [hp]
    simp [network, activation, block, affine, pooling, outputActivation,
      PolyNet.append, PolyNet.eval, PolyLayer.eval, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simpa [network, activation, block, affine, pooling, outputActivation,
      PolyNet.append, PolyNet.squares, PolyLayer.squares] using hd 0

example : ∃ (weights : Matrix (Fin 1) (Fin 2) ℤ) (bias : Fin 1 → ℤ),
    (∀ z : Fin 2 → ℤ, weights.mulVec z + bias = fun _ => z 0 + z 1 + 6) ∧
    (∀ x : Fin 2 → ℤ,
      outputActivation.eval (weights.mulVec (activation.eval x) + bias) 0 =
        (x 0 * x 0 + x 1 * x 1 + 6) * (x 0 * x 0 + x 1 * x 1 + 6)) := by
  obtain ⟨weights, bias, hblock, hreplace⟩ :=
    (exists_polynomials_totalDegree_le_and_weightedSum network).2
      2 1 activation block outputActivation rfl
      (by simp [block, affine, pooling, PolyNet.append, PolyNet.squares, PolyLayer.squares])
  refine ⟨weights, bias, ?_, ?_⟩
  · intro z
    rw [← hblock z]
    funext j
    simp [block, affine, pooling, PolyNet.append, PolyNet.eval,
      PolyLayer.eval, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · intro x
    rw [← hreplace x]
    simp [network, activation, block, affine, pooling, outputActivation,
      PolyNet.append, PolyNet.eval, PolyLayer.eval, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

end MathlibExtTest.ComputerScience.PolynomialNeuralNetworks
