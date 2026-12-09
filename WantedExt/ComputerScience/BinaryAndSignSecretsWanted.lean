/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.LWEWithSecretDistribution
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

open Cslib.Probability.PMF (uniformOfFintype)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open scoped Matrix

abbrev BinarySignSample (q n m : ℕ) :=
  Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)

def binaryToSign {q n m : ℕ} (p : BinarySignSample q n m) : BinarySignSample q n m :=
  let halfA := (2 : ZMod q)⁻¹ • p.1
  (halfA, p.2 - halfA *ᵥ (fun _ => 1))

def signToBinary {q n m : ℕ} (p : BinarySignSample q n m) : BinarySignSample q n m :=
  ((2 : ZMod q) • p.1, p.2 + p.1 *ᵥ (fun _ => 1))

def binarySignSampleData {q n m : ℕ} (p : BinarySignSample q n m) :
    ℕ × ℕ × ℕ × List (List ℕ) × List ℕ :=
  (q, n, m, List.ofFn (fun i => List.ofFn (fun j => (p.1 i j).val)),
    List.ofFn (fun i => (p.2 i).val))

/-- **Binary and sign secrets give equivalent LWE problems for odd moduli.**
For odd `q ≥ 3`, positive dimension `n` and sample count `m`, and any residue error law `χ`,
the maps `φ(A,b) = (2⁻¹ A, b - (2⁻¹ A)u)` and `ψ(A,b) = (2A, b + Au)`, where `u` is
the all-ones vector, send binary-secret LWE to sign-secret LWE and back, and preserve the
uniform public-sample law. The secrets become `2s - u` and `2⁻¹(s + u)`, respectively.
The coupling identities retain the same error vector, and composing any distinguisher with
the appropriate map preserves its advantage exactly, with independent uniform coins in any
finite nonempty coin type.

Both maps are computed by one pair of polynomial-time algorithms uniformly over all allowed
`q`, `n` and `m`. Their inputs and outputs are `(q,n,m,A,b)`, with residues represented by their
least nonnegative representatives, matrices by lists of rows and vectors by lists, using the
existing binary natural-number and self-delimiting product/list encodings. Time is polynomial
in the total encoded input length. Modulus, dimension, sample count and error law are unchanged;
no primality assumption is imposed.

Source: D. Micciancio, “On the Hardness of Learning With Errors with Binary Secrets”,
Theory of Computing 14(13):1–17, 2018, Lemmas 2.12–2.13 and the preceding remark,
https://doi.org/10.4086/toc.2018.v014a013. -/
theorem_wanted binaryAndSignSecretsEquivalent {q n m : ℕ} [NeZero q]
    (hq : 3 ≤ q) (hqodd : Odd q) (hn : 1 ≤ n) (hm : 1 ≤ m) (χ : PMF (ZMod q)) :
    let u : Fin n → ZMod q := fun _ => 1
    let σ : (Fin n → ZMod q) → (Fin n → ZMod q) := fun s => (2 : ZMod q) • s - u
    let τ : (Fin n → ZMod q) → (Fin n → ZMod q) := fun s => (2 : ZMod q)⁻¹ • (s + u)
    let μ₀₁ := modularSecrets q (binarySecrets n)
    let μsign := modularSecrets q (signSecrets n)
    let U := uniformOfFintype (BinarySignSample q n m)
    μ₀₁.map σ = μsign ∧
    μsign.map τ = μ₀₁ ∧
    (secretJoint (m := m) μ₀₁ χ).map (fun ω => (binaryToSign ω.1, σ ω.2)) =
      secretJoint (m := m) μsign χ ∧
    (secretJoint (m := m) μsign χ).map (fun ω => (signToBinary ω.1, τ ω.2)) =
      secretJoint (m := m) μ₀₁ χ ∧
    (secretLaw (m := m) μ₀₁ χ).map binaryToSign = secretLaw (m := m) μsign χ ∧
    (secretLaw (m := m) μsign χ).map signToBinary = secretLaw (m := m) μ₀₁ χ ∧
    U.map binaryToSign = U ∧
    U.map signToBinary = U ∧
    (∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q)
      (e : Fin m → ZMod q),
      binaryToSign (A, A *ᵥ s + e) =
        ((2 : ZMod q)⁻¹ • A, ((2 : ZMod q)⁻¹ • A) *ᵥ σ s + e) ∧
      signToBinary (A, A *ᵥ s + e) =
        ((2 : ZMod q) • A, ((2 : ZMod q) • A) *ᵥ τ s + e)) ∧
    (∀ (S : Type) [Fintype S] [Nonempty S]
      (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool),
      secretAdvantage μ₀₁ χ
          (fun A b c => D (binaryToSign (A, b)).1 (binaryToSign (A, b)).2 c) =
        secretAdvantage μsign χ D ∧
      secretAdvantage μsign χ
          (fun A b c => D (signToBinary (A, b)).1 (signToBinary (A, b)).2 c) =
        secretAdvantage μ₀₁ χ D) ∧
    (∃ f g : (ℕ × ℕ × ℕ × List (List ℕ) × List ℕ) →
        (ℕ × ℕ × ℕ × List (List ℕ) × List ℕ),
      IsPolyTime f ∧ IsPolyTime g ∧
      ∀ (q' n' m' : ℕ) [NeZero q'], 3 ≤ q' → Odd q' → 1 ≤ n' → 1 ≤ m' →
        ∀ p : BinarySignSample q' n' m',
          f (binarySignSampleData p) = binarySignSampleData (binaryToSign p) ∧
          g (binarySignSampleData p) = binarySignSampleData (signToBinary p))

end Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

end
