/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.Assumptions.LWE
public import CSLibExt.Crypto.PublicKey.Lattice.CenteredBinomial
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Nat.Log

/-!
# Exact sampling of LWE key-generation inputs from fair coins
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Lattice

open Cslib.Probability.PMF (uniformOfFintype)
open Cslib.Crypto.PublicKey.Assumptions (lweErrors lweReal)
open scoped Matrix Cslib.Probability.PMF

/-- The integer represented by a fixed-width binary expansion, least significant bit first. -/
def binaryFromCoins (w : ℕ) (bits : Fin w → Fin 2) : ℕ :=
  (finFunctionFinEquiv bits).val

/-- Reduction of a binary expansion into the residue ring. -/
def residueFromCoins (q w : ℕ) (bits : Fin w → Fin 2) : ZMod q :=
  (binaryFromCoins w bits : ZMod q)

/-- The signed difference of the numbers of ones in two disjoint blocks. -/
def errorFromCoins (η : ℕ+) (bits : Fin 2 × Fin (η : ℕ) → Fin 2) : ℤ :=
  (∑ i, ((bits (0, i)).val : ℤ)) - ∑ i, ((bits (1, i)).val : ℤ)

/-- Positions of the secret, matrix, and error bits of one finite tape. -/
abbrev LweCoinPositions (n m w : ℕ) (η : ℕ+) :=
  (Fin n × Fin w) ⊕ ((Fin m × Fin n) × Fin w) ⊕ (Fin m × (Fin 2 × Fin (η : ℕ)))

/-- **Exact sampling of LWE key-generation inputs from fair coins.** At modulus `2^w`,
binary expansion of `w` independent fair bits gives an exact uniform residue; disjoint blocks
give uniform vectors and matrices. Two blocks of `η` bits give the existing integer law
`centeredBinomial η`. The maps `secret`, `matrix`, and `errors` use disjoint positions of one
uniform tape, and their joint masses factor into all coordinate masses. The error marginal is
the existing `lweErrors` law after reduction modulo `2^w`.

The public matrix `[B t + e | B]` annihilates `(1, -t)` up to the error `e`. Its ordinary
observation `(B, B t + e)` has exactly the real decision-LWE experiment `lweReal`, for every
deterministic distinguisher. The augmented secret has a fixed first coordinate, so the
homogeneous representation is not a uniform secret in dimension `n + 1` and does not assert
the hardness assumption `Cslib.Crypto.PublicKey.Assumptions.DecisionLWE`.

For any positive modulus `q`, reduction of `Nat.clog 2 q + p` fair bits has statistical
distance at most `2⁻ᵖ` from uniform, per coefficient. Dimensions and `w` may be zero, including
the trivial modulus `2^0 = 1`; positive `η` matches the centered-binomial API.

Sources: ATLAS, "Exact sampling of LWE key-generation inputs from fair coins";
O. Regev, "On Lattices, Learning with Errors, Random Linear Codes, and Cryptography",
J. ACM 56(6) (2009), Sections 1–2; C. Peikert, "A Decade of Lattice Cryptography",
Found. Trends Theor. Comput. Sci. 10(4) (2016), Section 4.2.1. -/
theorem_wanted lweSamplingFromFairCoins (n m w : ℕ) (η : ℕ+) (q p : ℕ) [NeZero q] :
    let χ := (centeredBinomial η).map (fun z : ℤ => (z : ZMod (2 ^ w)))
    let tape := uniformOfFintype (LweCoinPositions n m w η → Fin 2)
    let secret := fun ω : LweCoinPositions n m w η → Fin 2 =>
      fun j : Fin n => residueFromCoins (2 ^ w) w (fun k => ω (Sum.inl (j, k)))
    let matrix := fun ω : LweCoinPositions n m w η → Fin 2 =>
      fun i : Fin m => fun j : Fin n => residueFromCoins (2 ^ w) w
        (fun k => ω (Sum.inr (Sum.inl ((i, j), k))))
    let errors := fun ω : LweCoinPositions n m w η → Fin 2 =>
      fun i : Fin m => (errorFromCoins η
        (fun k => ω (Sum.inr (Sum.inr (i, k)))) : ZMod (2 ^ w))
    ((uniformOfFintype (Fin w → Fin 2)).map (residueFromCoins (2 ^ w) w) =
      uniformOfFintype (ZMod (2 ^ w))) ∧
    ((uniformOfFintype (Fin n → Fin w → Fin 2)).map
      (fun b j => residueFromCoins (2 ^ w) w (b j)) =
      uniformOfFintype (Fin n → ZMod (2 ^ w))) ∧
    ((uniformOfFintype (Fin m → Fin n → Fin w → Fin 2)).map
      (fun b i j => residueFromCoins (2 ^ w) w (b i j)) =
      uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ∧
    ((uniformOfFintype (Fin 2 × Fin (η : ℕ) → Fin 2)).map (errorFromCoins η) =
      centeredBinomial η) ∧
    (tape.map errors = lweErrors χ m) ∧
    (∀ (B : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (t : Fin n → ZMod (2 ^ w))
        (e : Fin m → ZMod (2 ^ w)),
      (tape.map (fun ω => (matrix ω, secret ω, errors ω))) (B, t, e) =
        (∏ i, ∏ j, (uniformOfFintype (ZMod (2 ^ w))) (B i j)) *
          (∏ j, (uniformOfFintype (ZMod (2 ^ w))) (t j)) * ∏ i, χ (e i)) ∧
    (∀ ω : LweCoinPositions n m w η → Fin 2,
      Matrix.fromCols (fun i (_ : Unit) => (matrix ω *ᵥ secret ω + errors ω) i)
        (matrix ω) *ᵥ Sum.elim (fun _ => 1) (fun j => -secret ω j) = errors ω) ∧
    (∀ D : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → (Fin m → ZMod (2 ^ w)) → Unit → Bool,
      tape.map (fun ω => D (matrix ω) (matrix ω *ᵥ secret ω + errors ω) ()) =
        lweReal χ D) ∧
    dist ((uniformOfFintype (Fin (Nat.clog 2 q + p) → Fin 2)).map
      (residueFromCoins q (Nat.clog 2 q + p))) (uniformOfFintype (ZMod q)) ≤
        (2 : ℝ)⁻¹ ^ p

end Cslib.Crypto.PublicKey.Lattice

end
