/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.PauliGroup
public import Mathlib.GroupTheory.GroupExtension.Defs

/-!
# Pauli strings and the signed Pauli group as a finite Heisenberg group
-/

@[expose] public section

open scoped Matrix

namespace MathlibExt.QuantumInformation.PauliStringsHeisenbergWanted

open Cslib.CodingTheory

/-- Computational-basis labels for `n` qubits. -/
abbrev BitString (n : ℕ) := Fin n → ZMod 2

/-- Binary translation and phase-flip labels. -/
abbrev PhaseSpace (n : ℕ) := BitString n × BitString n

/-- A sign bit together with translation and phase-flip labels. -/
abbrev SignedCoordinates (n : ℕ) := ZMod 2 × PhaseSpace n

/-- Pauli strings act on the computational basis by translations and signs and are real
unitary matrices, with `Z^b X^a = (-1)^(a · b) X^a Z^b`. The signed Pauli group has coordinates
`(s,a,b)` representing `(-1)^s X^a Z^b`, multiplication
`(s+s'+b · a', a+a', b+b')`, and order `2^(2*n+1)`. It is a central extension of the additive
binary phase space by the sign group, with bilinear cocycle `b · a'`; the central sign `-1`
squares to the identity. This holds for every natural `n`, including zero.

Here the page's convention "modulo i" retains the signs: it is realized as the even-phase
subgroup of `PauliGroup n` via phase `2*s.val`.

Sources: A. Natarajan and T. Vidick, "A quantum linearity test for robustly verifying
entanglement", Proceedings of STOC 2017, 1003–1015; M. A. Nielsen and I. L. Chuang,
"Quantum Computation and Quantum Information: 10th Anniversary Edition", Cambridge University
Press, 2010. -/
public theorem_wanted pauli_strings_heisenberg (n : ℕ) :
    (∀ (a z : BitString n),
      CSS.pauli a 0 *ᵥ (Pi.single z 1 : BitString n → ℂ) = Pi.single (z + a) 1) ∧
    (∀ (b z : BitString n),
      CSS.pauli 0 b *ᵥ (Pi.single z 1 : BitString n → ℂ) =
        CSS.sign (b ⬝ᵥ z) • Pi.single z 1) ∧
    (∀ (a b : BitString n),
      CSS.pauli a b = CSS.pauli a 0 * CSS.pauli 0 b ∧
      (∀ u v, (CSS.pauli a b u v).im = 0) ∧
      CSS.pauli a b ∈ Matrix.unitaryGroup (BitString n) ℂ ∧
      CSS.pauli 0 b * CSS.pauli a 0 =
        CSS.sign (a ⬝ᵥ b) • (CSS.pauli a 0 * CSS.pauli 0 b)) ∧
    ∃ (H : Subgroup (PauliGroup n)) (e : SignedCoordinates n ≃ H)
      (E : GroupExtension (Multiplicative (ZMod 2)) H (Multiplicative (PhaseSpace n)))
      (c : LinearMap.BilinForm (ZMod 2) (PhaseSpace n)),
      (∀ t : SignedCoordinates n,
        (e t : PauliGroup n) = ⟨2 * (t.1.val : ZMod 4), t.2.1, t.2.2⟩ ∧
        PauliGroup.toMatrix (e t : PauliGroup n) =
          CSS.sign t.1 • CSS.pauli t.2.1 t.2.2) ∧
      e (0, 0, 0) = 1 ∧
      (∀ t u : SignedCoordinates n,
        e t * e u = e (t.1 + u.1 + t.2.2 ⬝ᵥ u.2.1, t.2.1 + u.2.1, t.2.2 + u.2.2)) ∧
      (∀ s : ZMod 2, E.inl (Multiplicative.ofAdd s) = e (s, 0, 0)) ∧
      (∀ t : SignedCoordinates n, E.rightHom (e t) = Multiplicative.ofAdd t.2) ∧
      (∀ (s : ZMod 2) (P : H), Commute (E.inl (Multiplicative.ofAdd s)) P) ∧
      (∀ u v : PhaseSpace n, c u v = u.2 ⬝ᵥ v.1) ∧
      (∀ u : PhaseSpace n, c 0 u = 0 ∧ c u 0 = 0) ∧
      (∀ u v w : PhaseSpace n, c u v + c (u + v) w = c v w + c u (v + w)) ∧
      (∀ u v : PhaseSpace n,
        e (0, u) * e (0, v) = E.inl (Multiplicative.ofAdd (c u v)) * e (0, u + v)) ∧
      Nat.card H = 2 ^ (2 * n + 1) ∧
      PauliGroup.toMatrix (e (1, 0, 0) : PauliGroup n) = -1 ∧
      e (1, 0, 0) * e (1, 0, 0) = 1

end MathlibExt.QuantumInformation.PauliStringsHeisenbergWanted
