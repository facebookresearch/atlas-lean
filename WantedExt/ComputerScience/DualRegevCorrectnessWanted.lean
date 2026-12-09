/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.Lattice.HalfModulusBitDecoding
public import WantedExt.ComputerScience.DualRegevEncryptionWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Cslib.Crypto.PublicKey.DualRegev

open Cslib.Crypto.PublicKey.MLKEM
open scoped Matrix

/-- **Correctness of dual-Regev decryption.** For `q = 2^w` with `w ≥ 1` and positive
dimensions `n, m`, every key `(A, u)` with `u = eᵀ A` and every ciphertext
`(b, c₀)` with `b = A s + x` and `c₀ = ⟨u, s⟩ + x₀ + μ 2^(w-1)` (integer errors reduced
modulo `q`) has decryption residual `c₀ - ⟨e, b⟩ = μ 2^(w-1) + (x₀ - ⟨e, x⟩)` in `ZMod q`;
the terms in `s` cancel. If `|e i| ≤ β` for all `i` and `|x i|, |x₀| ≤ η`, the integer
noise satisfies `|x₀ - ⟨e, x⟩| ≤ m * β * η + η`, so one-bit coefficient compression of
the residual recovers `μ` whenever `4 * (m * β * η + η) < q`. For binary secrets this
is `4 * (m * η + η) < q`, matching the decryption equation of `exists_scheme`.

Sources: C. Gentry, C. Peikert and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
Cryptographic Constructions*, STOC 2008; C. Peikert, *A Decade of Lattice Cryptography*,
Foundations and Trends in Theoretical Computer Science 10(4) (2016). -/
theorem_wanted decryption_correctness (w n m β η : ℕ) (hw : 1 ≤ w) (hn : 1 ≤ n)
    (hm : 1 ≤ m) :
    (∀ (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (e : Fin m → ℤ)
      (s : Fin n → ZMod (2 ^ w)) (x : Fin m → ℤ) (x₀ : ℤ) (μ : Bool),
      let u := (fun i => (e i : ZMod (2 ^ w))) ᵥ* A;
      let b := A *ᵥ s + fun i => (x i : ZMod (2 ^ w));
      let c₀ := dotProduct u s + (x₀ : ZMod (2 ^ w)) +
        ((μ.toNat * 2 ^ (w - 1) : ℕ) : ZMod (2 ^ w));
      c₀ - dotProduct (fun i => (e i : ZMod (2 ^ w))) b =
        ((μ.toNat * 2 ^ (w - 1) : ℕ) : ZMod (2 ^ w)) +
          ((x₀ - dotProduct e x : ℤ) : ZMod (2 ^ w))) ∧
    (∀ (e : Fin m → ℤ) (x : Fin m → ℤ) (x₀ : ℤ),
      (∀ i, |e i| ≤ (β : ℤ)) → (∀ i, |x i| ≤ (η : ℤ)) → |x₀| ≤ (η : ℤ) →
        |x₀ - dotProduct e x| ≤ ((m * β * η + η : ℕ) : ℤ)) ∧
    (∀ (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (e : Fin m → ℤ)
      (s : Fin n → ZMod (2 ^ w)) (x : Fin m → ℤ) (x₀ : ℤ) (μ : Bool),
      (∀ i, |e i| ≤ (β : ℤ)) → (∀ i, |x i| ≤ (η : ℤ)) → |x₀| ≤ (η : ℤ) →
        4 * ((m * β * η + η : ℕ) : ℤ) < (2 ^ w : ℤ) →
        let u := (fun i => (e i : ZMod (2 ^ w))) ᵥ* A;
        let b := A *ᵥ s + fun i => (x i : ZMod (2 ^ w));
        let c₀ := dotProduct u s + (x₀ : ZMod (2 ^ w)) +
          ((μ.toNat * 2 ^ (w - 1) : ℕ) : ZMod (2 ^ w));
        (coefficientCompression (2 ^ w) 1).1
          (c₀ - dotProduct (fun i => (e i : ZMod (2 ^ w))) b) =
          (μ.toNat : ZMod 2)) ∧
    (∀ (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (e : Fin m → Bool)
      (s : Fin n → ZMod (2 ^ w)) (x : Fin m → ℤ) (x₀ : ℤ) (μ : Bool),
      (∀ i, |x i| ≤ (η : ℤ)) → |x₀| ≤ (η : ℤ) →
        4 * ((m * η + η : ℕ) : ℤ) < (2 ^ w : ℤ) →
        let u := (fun i => (e i).toNat : Fin m → ZMod (2 ^ w)) ᵥ* A;
        let b := A *ᵥ s + fun i => (x i : ZMod (2 ^ w));
        let c₀ := dotProduct u s + (x₀ : ZMod (2 ^ w)) +
          ((μ.toNat * 2 ^ (w - 1) : ℕ) : ZMod (2 ^ w));
        (coefficientCompression (2 ^ w) 1).1
          (c₀ - dotProduct (fun i => (e i).toNat : Fin m → ZMod (2 ^ w)) b) =
          (μ.toNat : ZMod 2))

end Cslib.Crypto.PublicKey.DualRegev
