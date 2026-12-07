/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/OEIS/357513.lean` (google-deepmind/formal-conjectures, commit
9dcbcfabb8e94866f6a83418c0707a3dc7c25f7f):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# OEIS A357513
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA357513Wanted

/-! Source record `FC-OeisA357513`, ported from FormalConjectures
`OEIS/357513.lean` and checked against oeis.org/A357513. Apéry-like
supercongruences. Test evaluations are omitted because proofs live upstream.
Status: both the specific and generalized supercongruences are proved; the
generalized result below records the exact exceptional primes. -/

/-- Numerator of harmonic-like binomial sums. -/
def a (n : ℕ) : ℕ :=
  (∑ k ∈ (Finset.Icc 1 n),
    ((n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) ^ 2) / k ^ 3).num.natAbs

/-- `a(p-1) ≡ 0 (mod p⁴)` for primes `p ≥ 3`, `p ≠ 7`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def a357513_supercongruence : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime) (_h_ge3 : p ≥ 3) (_h_neq7 : p ≠ 7),
    (a (p - 1) : ℤ) ≡ 0 [ZMOD (p : ℤ) ^ 4]

/-- Generalized numerator with `k^{2m+1}` denominators. -/
noncomputable def u (m : ℕ) (n : ℕ) : ℕ :=
  (∑ k ∈ (Finset.Icc 1 n),
    ((n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) ^ 2) /
      k ^ (2 * m + 1)).num.natAbs

/-- The generalized supercongruence, including the exact exceptional primes:
the congruence fails precisely when `p - 1 ∣ 2m + 4` and `p ∤ 2m + 7`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def general_supercongruence : Prop :=
  ∀ (m p : ℕ), p.Prime →
    ((↑(u m (p - 1)) : ZMod (p ^ 4)) = 0 ↔
      ¬ ((p - 1) ∣ 2 * m + 4 ∧ ¬ p ∣ 2 * m + 7))

/--
Claimed to hold (unrefereed): Both congruence targets hold. The pinned upstream key congruence and sufficiency
proof were replayed, and necessity plus the exact iff were kernel-checked against verbatim
repository definitions in Lean 4.36, with only the standard axioms. The statement is separately
compiled with repository Lean 4.35; no proof is imported. This target is claimed to hold (unrefereed): The m=1
specialization of the kernel-checked exact iff gives the specific congruence for primes p >= 3
with p != 7; the excluded primes are exactly 2 and 7. Source: O. Kutal, A357513_conjecture,
Proof.lean at 59c677df3563c4c506dfafcdf45237475140bb86,
https://github.com/TheSil/A357513_conjecture/blob/59c677df3563c4c506dfafcdf45237475140bb86/Proof.lean.
Moved from `OpenConjectures/NumberTheory/OeisA357513`.
-/
public theorem_wanted a357513_supercongruence_holds : a357513_supercongruence

/--
Claimed to hold (unrefereed): Both congruence targets hold. The pinned upstream key congruence and sufficiency
proof were replayed, and necessity plus the exact iff were kernel-checked against verbatim
repository definitions in Lean 4.36, with only the standard axioms. The statement is separately
compiled with repository Lean 4.35; no proof is imported. This target is claimed to hold (unrefereed): The exact iff,
including necessity, was kernel-checked from the upstream key congruence over the verbatim
repository definitions (Lean 4.36, standard axioms only). Source: O. Kutal, A357513_conjecture,
Proof.lean at 59c677df3563c4c506dfafcdf45237475140bb86,
https://github.com/TheSil/A357513_conjecture/blob/59c677df3563c4c506dfafcdf45237475140bb86/Proof.lean.
Moved from `OpenConjectures/NumberTheory/OeisA357513`.
-/
public theorem_wanted general_supercongruence_holds : general_supercongruence

end MathlibExt.NumberTheory.OeisA357513Wanted
