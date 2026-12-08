/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Mul

/-!
# Polynomial neural networks for homomorphic inference

CryptoNets represents fixed-precision inputs, weights, and biases by scaled integers.
The evaluator knows the weights and biases in the clear. Square activation replaces
sigmoid or rectified linear activation, and window sums without division replace
max pooling. The source recommends taking these replacements into account during training.

The integer arithmetic below describes the network before encryption: homomorphic
addition, multiplication by plaintext weights, and squaring evaluate its operations.
-/

@[expose] public section

namespace Cslib.MachineLearning.CryptoNets

/-- A layer from $\mathbb{Z}^m$ to $\mathbb{Z}^n$ with input-independent coefficients: a weighted
sum $z \mapsto Wz + b$ with an integer $n \times m$ matrix $W$ and bias $b \in \mathbb{Z}^n$; the
coordinatewise square ($m = n$); or a pooling layer given by a finite window $S_j$ of input
indices for each output $j$. -/
inductive PolyLayer : ℕ → ℕ → Type where
  | weightedSum {m n : ℕ} (weights : Matrix (Fin n) (Fin m) ℤ)
      (bias : Fin n → ℤ) : PolyLayer m n
  | square {n : ℕ} : PolyLayer n n
  | pool {m n : ℕ} (windows : Fin n → Finset (Fin m)) : PolyLayer m n

/-- Evaluate a layer at $z \in \mathbb{Z}^m$: $Wz + b$ for a weighted sum, $(z_j^2)_j$ for the
square layer, and $(\sum_{i \in S_j} z_i)_j$ for pooling. Only the square layer multiplies two
input-dependent values. -/
def PolyLayer.eval {m n : ℕ} (layer : PolyLayer m n) (z : Fin m → ℤ) : Fin n → ℤ :=
  match layer with
  | .weightedSum weights bias => weights.mulVec z + bias
  | .square => fun j => z j * z j
  | .pool windows => fun j => ∑ i ∈ windows j, z i

/-- The contribution of a layer to the number of square layers. -/
def PolyLayer.squares {m n : ℕ} (layer : PolyLayer m n) : ℕ :=
  match layer with
  | .weightedSum _ _ => 0
  | .square => 1
  | .pool _ => 0

/-- A finite feed-forward network with matching consecutive layer dimensions. -/
inductive PolyNet : ℕ → ℕ → Type where
  | nil {n : ℕ} : PolyNet n n
  | cons {m k n : ℕ} (layer : PolyLayer m k) (tail : PolyNet k n) : PolyNet m n

/-- Evaluate the layers in feed-forward order. -/
def PolyNet.eval {m n : ℕ} (net : PolyNet m n) (x : Fin m → ℤ) : Fin n → ℤ :=
  match net with
  | .nil => x
  | .cons layer tail => tail.eval (layer.eval x)

/-- Concatenate two networks with compatible dimensions. -/
def PolyNet.append {m k n : ℕ} (front : PolyNet m k) (back : PolyNet k n) : PolyNet m n :=
  match front with
  | .nil => back
  | .cons layer tail => .cons layer (tail.append back)

/-- Count square layers, independently of the number of affine or pooling layers. -/
def PolyNet.squares {m n : ℕ} (net : PolyNet m n) : ℕ :=
  match net with
  | .nil => 0
  | .cons layer tail => layer.squares + tail.squares

/-- **Polynomial semantics of CryptoNets.** Each coordinate of a finite network is an
integer multivariate polynomial of total degree at most `2^L`, where `L` is the number
of square layers. Every square-free network, including any consecutive square-free
block of a larger network, has one integer weighted-sum representation valid for all
inputs; replacing the block preserves the larger network's output. Layer dimensions and
pooling windows are finite; weights and biases are public
integer data independent of the input. The layer syntax and evaluation permit products
of two input-dependent values only at square activations.

Source: R. Gilad-Bachrach et al., *CryptoNets: Applying Neural Networks to Encrypted
Data with High Throughput and Accuracy*, ICML 2016, PMLR 48, §2 and §§3.2.1–3.2.5,
https://proceedings.mlr.press/v48/gilad-bachrach16.html.
The earlier polynomial-approximation approach is P. Xie et al., *Crypto-Nets: Neural
Networks over Encrypted Data*, arXiv:1412.6181 (2014). -/
theorem_wanted exists_polynomials_totalDegree_le_and_weightedSum {m n : ℕ}
    (net : PolyNet m n) :
    (∃ p : Fin n → MvPolynomial (Fin m) ℤ,
      (∀ (x : Fin m → ℤ) (j : Fin n), MvPolynomial.eval x (p j) = net.eval x j) ∧
      (∀ j : Fin n, (p j).totalDegree ≤ 2 ^ net.squares)) ∧
    (∀ (a b : ℕ) (front : PolyNet m a) (block : PolyNet a b) (back : PolyNet b n),
      net = front.append (block.append back) → block.squares = 0 →
        ∃ (weights : Matrix (Fin b) (Fin a) ℤ) (bias : Fin b → ℤ),
          (∀ z : Fin a → ℤ, block.eval z = weights.mulVec z + bias) ∧
          (∀ x : Fin m → ℤ,
            net.eval x = back.eval (weights.mulVec (front.eval x) + bias)))

end Cslib.MachineLearning.CryptoNets
