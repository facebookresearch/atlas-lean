/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/OEIS/1818.lean` (google-deepmind/formal-conjectures, commit
1bb238f2be65a7d796fb29a15f1c89f764062515):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# OEIS A001818
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA001818Wanted

/-! Source record `FC-OeisA001818`, ported from FormalConjectures
`OEIS/1818.lean` and checked against oeis.org/A001818. Squares of double
factorials; `Matrix.permanent` and `IsPrimitiveRoot` are Mathlib's. Test
evaluations omitted (proofs live upstream). Status: resolved true (both
permanent identities established: She–Sun–Xia and Yang–Zhang). -/

/-- Squares of double factorials. -/
def a (n : ℕ) : ℕ :=
  (∏ k ∈ Finset.range n, (2 * k + 1)) ^ 2

/-- Characteristic matrix entries over `ZMod (p^2)`. -/
noncomputable def fEntry {p : ℕ} (i j : ℕ) : ZMod (p ^ 2) :=
  let R := ZMod (p ^ 2)
  if i = j then
    1
  else
    let iInt : ℤ := i
    let jInt : ℤ := j
    let num : R := (iInt + jInt : ℤ)
    let den : R := (iInt - jInt : ℤ)
    num * den⁻¹

/-- The permanent at roots of unity equals the sequence. -/
def conjecture1 : Prop :=
  ∀ (n : ℕ) (_hn : 1 ≤ n), ∀ (ζ : ℂ),
    IsPrimitiveRoot ζ (2 * n) →
    Matrix.permanent (fun (i j : Fin (2 * n)) =>
      if i = j then
        (1 : ℂ)
      else
        (1 + ζ ^ (i.val - j.val : ℤ)) / (1 - ζ ^ (i.val - j.val : ℤ))) =
      (a n : ℂ)

/-- The permanent over `ZMod (p^2)` matches the sequence. -/
def conjecture2 : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime) (_h_odd : p ≠ 2),
    let N : ℕ := p - 1
    let R := ZMod (p ^ 2)
    let Idx := Fin N
    let M : Matrix Idx Idx R := fun i j => fEntry (i.val + 1) (j.val + 1)
    (M.permanent : R) = (a ((p - 1) / 2) : R)

/--
Resolved true: conjecture1 = She-Sun-Xia (arXiv:2208.12167v2) application: for zeta a primitive
2n-th root of unity, sum_tau prod_{tau(j)!=j} (1+zeta^{j-tau(j)})/(1-zeta^{j-tau(j)}) =
((2n-1)!!)^2, i.e. the permanent with diagonal 1; Lean uses 0-based indices
(difference-invariant) and integer exponent i-j. conjecture2 = Yang-Zhang arXiv:2605.19502v3
Proposition 18: per(I_{p-1}+R_p) = ((p-2)!!)^2 mod p^2, R_p off-diagonal (i+j)/(i-j), i.e.
diagonal 1, indices 1..p-1; a((p-1)/2) = ((p-2)!!)^2. OEIS A001818 (edited Jul 2026) records
both conjectures proved. Both hold. This records external mathematics; no external Lean proof
was replayed or imported by this migration. This target holds: Target conjecture1 holds.
conjecture1 = She-Sun-Xia (arXiv:2208.12167v2) application: for zeta a primitive 2n-th root of
unity, sum_tau prod_{tau(j)!=j} (1+zeta^{j-tau(j)})/(1-zeta^{j-tau(j)}) = ((2n-1)!!)^2, i.e. the
permanent with diagonal 1; Lean uses 0-based indices (difference-invariant) and integer exponent
i-j. conjecture2 = Yang-Zhang arXiv:2605.19502v3 Proposition 18: per(I_{p-1}+R_p) = ((p-2)!!)^2
mod p^2, R_p off-diagonal (i+j)/(i-j), i.e. diagonal 1, indices 1..p-1; a((p-1)/2) =
((p-2)!!)^2. OEIS A001818 (edited Jul 2026) records both conjectures proved. Both hold. Source:
Y.-F. She, Z.-W. Sun, W. Xia, A novel permanent identity with applications, arXiv:2208.12167v2,
https://arxiv.org/abs/2208.12167; Y. Yang and Y. Zhang, Sun-type determinant and permanent
congruences, arXiv:2605.19502v3, Proposition 18, https://arxiv.org/abs/2605.19502v3; OEIS
A001818, https://oeis.org/A001818. Moved from `OpenConjectures/NumberTheory/OeisA001818`.
-/
public theorem_wanted conjecture1_holds : conjecture1

/--
Claimed to hold (unrefereed): conjecture1 = She-Sun-Xia (arXiv:2208.12167v2) application: for zeta a primitive
2n-th root of unity, sum_tau prod_{tau(j)!=j} (1+zeta^{j-tau(j)})/(1-zeta^{j-tau(j)}) =
((2n-1)!!)^2, i.e. the permanent with diagonal 1; Lean uses 0-based indices
(difference-invariant) and integer exponent i-j. conjecture2 = Yang-Zhang arXiv:2605.19502v3
Proposition 18: per(I_{p-1}+R_p) = ((p-2)!!)^2 mod p^2, R_p off-diagonal (i+j)/(i-j), i.e.
diagonal 1, indices 1..p-1; a((p-1)/2) = ((p-2)!!)^2. OEIS A001818 (edited Jul 2026) records
both conjectures proved. Both hold. This records external mathematics; no external Lean proof
was replayed or imported by this migration. This target is claimed to hold (unrefereed): Target conjecture2 is claimed to hold.
conjecture1 = She-Sun-Xia (arXiv:2208.12167v2) application: for zeta a primitive 2n-th root of
unity, sum_tau prod_{tau(j)!=j} (1+zeta^{j-tau(j)})/(1-zeta^{j-tau(j)}) = ((2n-1)!!)^2, i.e. the
permanent with diagonal 1; Lean uses 0-based indices (difference-invariant) and integer exponent
i-j. conjecture2 = Yang-Zhang arXiv:2605.19502v3 Proposition 18: per(I_{p-1}+R_p) = ((p-2)!!)^2
mod p^2, R_p off-diagonal (i+j)/(i-j), i.e. diagonal 1, indices 1..p-1; a((p-1)/2) =
((p-2)!!)^2. OEIS A001818 (edited Jul 2026) records both conjectures proved. Both hold. Source:
Y.-F. She, Z.-W. Sun, W. Xia, A novel permanent identity with applications, arXiv:2208.12167v2,
https://arxiv.org/abs/2208.12167; Y. Yang and Y. Zhang, Sun-type determinant and permanent
congruences, arXiv:2605.19502v3, Proposition 18, https://arxiv.org/abs/2605.19502v3; OEIS
A001818, https://oeis.org/A001818. Moved from `OpenConjectures/NumberTheory/OeisA001818`.
-/
public theorem_wanted conjecture2_holds : conjecture2

end MathlibExt.NumberTheory.OeisA001818Wanted
