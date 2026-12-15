/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.HomomorphicEvaluation
public import MathlibExt.ComputerScience.PolynomialNeuralNetworks

/-!
# Homomorphic inference for polynomial neural networks

This module gives a circuit signature whose operation labels expose public integer coefficients and
constants, a compilation specification for `Cslib.MachineLearning.CryptoNets.PolyNet`, and a generic
exact-integer homomorphic-evaluation predicate. CryptoNets obtains its integer inputs, weights, and
biases by scaling fixed-precision reals, but the source does not select one rounding or encoding
relation to formalize.

The concrete CryptoNets plaintexts are in a polynomial ring modulo `t`, and correctness depends on
avoiding plaintext wraparound and excessive ciphertext noise. Thus `inferenceSpaces` and
`HomomorphicallyEvaluates` give exact-integer semantics for the reusable generic homomorphic API;
they do not claim that the source's concrete scheme works on all integers. Plaintext ranges, noise,
CRT over several plaintext moduli, and slot batching belong to the page's later expansion.

## References

* [R. Gilad-Bachrach et al., *CryptoNets: Applying Neural Networks to Encrypted Data with High
  Throughput and Accuracy* (§2 and §§3.2.1–3.2.2)][giladbachrach2016cryptonets].
-/

@[expose] public section

open Cslib.Circuits Cslib.Crypto.Homomorphic Computability

namespace Cslib.MachineLearning.CryptoNets

/-- Arithmetic gates for homomorphic polynomial-network inference. Public scalar multiplication and
public constants carry input-independent integer weights and biases in the circuit description;
`square` is the only gate that multiplies two input-dependent values. -/
inductive InferenceOp where
  | add
  | mulPublic (coefficient : ℤ)
  | publicConst (value : ℤ)
  | square

/-- The circuit signature of addition, multiplication by a public integer, public constants, and
squaring. -/
abbrev inferenceSignature : Signature where
  Op := InferenceOp
  Arity
    | .add => 2
    | .mulPublic _ => 1
    | .publicConst _ => 0
    | .square => 1

/-- Cleartext integer semantics of the homomorphic-inference gates. -/
def inferenceInterpretation : Interpretation inferenceSignature ℤ
  | .add, x => x 0 + x 1
  | .mulPublic coefficient, x => coefficient * x 0
  | .publicConst value, _ => value
  | .square, x => x 0 * x 0

/-- A compilation of an integer polynomial network to one arithmetic circuit per output. The
circuit vocabulary makes every coefficient and constant public syntax rather than an encrypted
input. Cleartext evaluation of each circuit agrees with `PolyNet.eval` on every integer input. -/
structure HomomorphicInferenceSpec {m n : ℕ} (net : PolyNet m n) where
  /-- The one-output circuit for each network output coordinate. -/
  circuit : Fin n → Circuit inferenceSignature m 1
  /-- Cleartext correctness of every compiled output circuit. -/
  computes : ∀ (x : Fin m → ℤ) (j : Fin n),
    (circuit j).eval inferenceInterpretation x 0 = net.eval x j

/-- **Exact integer circuit semantics for CryptoNets inference.** For every `PolyNet`, construct one
circuit over `inferenceSignature` per output whose cleartext integer evaluation equals
`PolyNet.eval` on every input. The signature exposes input-independent integer coefficients and
constants as public operation labels; only `square` multiplies two input-dependent values.

CryptoNets obtains the integer model by scaling fixed-precision reals (§2), but does not choose one
rounding or encoding relation for those reals. This target therefore starts with the existing
integer `PolyNet` model rather than adding an arbitrary fixed-point encoding.

Source: [R. Gilad-Bachrach et al., *CryptoNets: Applying Neural Networks to Encrypted Data with
High Throughput and Accuracy* (§2 and §§3.2.1–3.2.2)][giladbachrach2016cryptonets]. -/
def_wanted homomorphicInference {m n : ℕ} (net : PolyNet m n) :
  HomomorphicInferenceSpec net

/-- Generic exact-integer homomorphic-encryption spaces for the inference signature. These are not
the concrete CryptoNets plaintext spaces, which are polynomial rings modulo `t`; the source does not
prove correctness for all integer messages outside the plaintext range. -/
abbrev inferenceSpaces (SecretKey Ciphertext : Type) (messageCode : Encoding ℤ Bool)
    (secretCode : Encoding SecretKey Bool) (cipherCode : Encoding Ciphertext Bool) :
    Spaces inferenceSignature where
  Message := ℤ
  SecretKey := SecretKey
  Ciphertext := Ciphertext
  gates := inferenceInterpretation
  messageCode := messageCode
  secretCode := secretCode
  cipherCode := cipherCode

/-- A scheme homomorphically evaluates a compiled polynomial network with error at most `δ` when
`EvaluationErrorAtMost` holds for every one-output circuit in the specification. This is a generic
exact-integer property. CryptoNets instead evaluates encoded messages modulo `t`, with correctness
limited by plaintext range and ciphertext noise; the source does not establish this property for all
integer messages. -/
def HomomorphicallyEvaluates {m n : ℕ} {net : PolyNet m n}
    (spec : HomomorphicInferenceSpec net) {SecretKey Ciphertext : Type}
    (messageCode : Encoding ℤ Bool) (secretCode : Encoding SecretKey Bool)
    (cipherCode : Encoding Ciphertext Bool)
    (S : Scheme (inferenceSpaces SecretKey Ciphertext messageCode secretCode cipherCode))
    (δ : ℝ) : Prop :=
  ∀ j, EvaluationErrorAtMost S (spec.circuit j) δ

end Cslib.MachineLearning.CryptoNets
