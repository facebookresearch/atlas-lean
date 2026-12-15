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
# Fixed-point homomorphic inference for polynomial neural networks

This module gives exact scaled-integer semantics for fixed-point values, a circuit signature whose
operation labels expose public integer coefficients and constants, a compilation specification for
`Cslib.MachineLearning.CryptoNets.PolyNet`, and its homomorphic-evaluation correctness predicate.

## References

* [R. Gilad-Bachrach et al., *CryptoNets: Applying Neural Networks to Encrypted Data with High
  Throughput and Accuracy* (§2 and §§3.2.1–3.2.2)][giladbachrach2016cryptonets].
-/

@[expose] public section

open Cslib.Circuits Cslib.Crypto.Homomorphic Computability

namespace Cslib.MachineLearning.CryptoNets

/-- A fixed-point real represented by the integer obtained after multiplication by a positive
scale. Its represented real value is `scaled / scale`. -/
structure FixedPoint (scale : ℕ+) where
  /-- The integer encoding of the fixed-point value. -/
  scaled : ℤ

/-- The real value represented by a scaled integer. -/
noncomputable def FixedPoint.toReal {scale : ℕ+} (x : FixedPoint scale) : ℝ :=
  (x.scaled : ℝ) / (scale : ℝ)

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

/-- A compilation of an integer polynomial network to one arithmetic circuit per output at a
fixed-point scale. The circuit vocabulary makes every weight and bias public syntax rather than an
encrypted input. Its cleartext evaluation agrees with `PolyNet.eval` on every scaled integer
input. -/
structure HomomorphicInferenceSpec {m n : ℕ} (scale : ℕ+) (net : PolyNet m n) where
  /-- The one-output circuit for each network output coordinate. -/
  circuit : Fin n → Circuit inferenceSignature m 1
  /-- Cleartext correctness of every compiled output circuit on fixed-point encodings. -/
  computes : ∀ (x : Fin m → FixedPoint scale) (j : Fin n),
    (circuit j).eval inferenceInterpretation (fun i => (x i).scaled) 0 =
      net.eval (fun i => (x i).scaled) j

/-- **CryptoNets fixed-point homomorphic inference.** At any positive fixed-point scale, compile a
`PolyNet` whose inputs, public weights, and public biases are scaled integers into one arithmetic
circuit for each output coordinate. Affine and pooling layers use addition, public constants, and
multiplication by public integers; square layers use ciphertext multiplication. Cleartext circuit
evaluation agrees with `PolyNet.eval` on every value encoded at the chosen scale. A homomorphic
scheme over `inferenceSignature` evaluates these same circuits on encryptions of the scaled inputs;
`HomomorphicallyEvaluates` states its decryption guarantee.

Source: [R. Gilad-Bachrach et al., *CryptoNets: Applying Neural Networks to Encrypted Data with
High Throughput and Accuracy* (§2 and §§3.2.1–3.2.2)][giladbachrach2016cryptonets]. -/
def_wanted homomorphicInference {m n : ℕ} (scale : ℕ+) (net : PolyNet m n) :
  HomomorphicInferenceSpec scale net

/-- Integer-message homomorphic-encryption spaces for CryptoNets inference. The message gates are
exactly the clear addition, public-scalar multiplication, public-constant, and square semantics used
by `homomorphicInference`. -/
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

/-- A homomorphic scheme evaluates a compiled polynomial network with error at most `δ` when each
one-output circuit has evaluation error at most `δ`. By `HomomorphicInferenceSpec.computes`,
decrypting each evaluated ciphertext then yields the corresponding `PolyNet.eval` coordinate except
with that error. The weights and biases are plaintext because they occur in public `mulPublic` and
`publicConst` operation labels, not among the encrypted inputs. -/
def HomomorphicallyEvaluates {m n : ℕ} {scale : ℕ+} {net : PolyNet m n}
    (spec : HomomorphicInferenceSpec scale net) {SecretKey Ciphertext : Type}
    (messageCode : Encoding ℤ Bool) (secretCode : Encoding SecretKey Bool)
    (cipherCode : Encoding Ciphertext Bool)
    (S : Scheme (inferenceSpaces SecretKey Ciphertext messageCode secretCode cipherCode))
    (δ : ℝ) : Prop :=
  ∀ j, EvaluationErrorAtMost S (spec.circuit j) δ

end Cslib.MachineLearning.CryptoNets
