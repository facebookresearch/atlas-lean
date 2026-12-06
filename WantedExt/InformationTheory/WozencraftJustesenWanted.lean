/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.ReedSolomon
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace InformationTheory

/-- The Wozencraft block at nonzero position `u`, under the additive binary identification `φ`. -/
def wozencraftEncode {F : Type*} [Field F] {b : ℕ}
    (φ : F ≃+ (Fin b → ZMod 2)) (u : Fˣ) (a : F) : Fin (b + b) → ZMod 2 :=
  Fin.append (φ a) (φ ((u : F) * a))

/-- The image of the Reed–Solomon code on all nonzero field elements under the
position-dependent Wozencraft encoders. -/
noncomputable def justesenCode {F : Type*} [Field F] [Finite F] {b : ℕ}
    (φ : F ≃+ (Fin b → ZMod 2)) (K : ℕ) : Set (Fˣ × Fin (b + b) → ZMod 2) :=
  (fun (c : Fin (Nat.card Fˣ) → F) (i : Fˣ × Fin (b + b)) ↦
      wozencraftEncode φ i.1 (c (Finite.equivFin Fˣ i.1)) i.2) ''
    (Cslib.CodingTheory.ReedSolomon.code
      (fun i ↦ ((Finite.equivFin Fˣ).symm i : F)) K : Set (Fin (Nat.card Fˣ) → F))

/-- Wozencraft encodings and the binary Justesen construction over a finite field of
`q = 2^b` elements with an additive binary identification `φ`. At a nonzero position `u`,
the `2b`-bit block for `a` is `(φ(a), φ(ua))`; nonzero symbols at distinct positions have
distinct blocks, including when the symbols are equal. For `K ≤ q - 1`, concatenating
these blocks for the Reed–Solomon evaluations at all nonzero field elements gives exactly
the words described by polynomials of degree less than `K`, with length `2b(q - 1)` and
`q^K = 2^(bK)` codewords. The inner encoder is fixed by its position, with no search for
an inner code. Using polynomial degree includes the zero polynomial when `K = 0`.

Sources: J. Justesen, "Class of Constructive Asymptotically Good Algebraic Codes",
IEEE Transactions on Information Theory (1972); V. Guruswami, A. Rudra, M. Sudan,
*Essential Coding Theory*, draft book (2019), the Wozencraft and Justesen constructions. -/
theorem_wanted wozencraftJustesen (F : Type*) [Field F] [Finite F] (q b K : ℕ)
    (hcard : Nat.card F = q) (hq : q = 2 ^ b) (φ : F ≃+ (Fin b → ZMod 2))
    (hK : K ≤ q - 1) :
    (∀ (u : Fˣ) (a : F),
      wozencraftEncode φ u a = Fin.append (φ a) (φ ((u : F) * a))) ∧
    (∀ (u v : Fˣ) (a a' : F), a ≠ 0 → a' ≠ 0 → u ≠ v →
      wozencraftEncode φ u a ≠ wozencraftEncode φ v a') ∧
    (∀ w : Fˣ × Fin (b + b) → ZMod 2,
      w ∈ justesenCode φ K ↔ ∃ p : Polynomial F, p.degree < K ∧
        ∀ (u : Fˣ) (j : Fin (b + b)),
          w (u, j) = wozencraftEncode φ u (p.eval (u : F)) j) ∧
    Nat.card (Fˣ × Fin (b + b)) = 2 * b * (q - 1) ∧
    Nat.card (justesenCode φ K) = q ^ K ∧ q ^ K = 2 ^ (b * K)

end InformationTheory
