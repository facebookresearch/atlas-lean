/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_ModularForm_coeffHeckeT_comm.lean`,
`P2M/Sol/S_ModularForm_coeffHeckeT_comm.lean`,
`Theorems/Thm_ModularForm_coeffHeckeT_coeffHeckeU_comm.lean`
and
`P2M/Sol/S_ModularForm_coeffHeckeT_coeffHeckeU_comm.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeOperator

/-!
# Commutation of the Hecke operators on coefficient sequences at coprime indices

The Hecke operators `ModularForm.coeffHeckeT` and `ModularForm.coeffHeckeU` on
`q`-expansion coefficient sequences, defined in
`MathlibExt.NumberTheory.ModularForms.HeckeOperator`, commute at coprime indices:
`coeffHeckeU p a n = a (n * p)` and
`coeffHeckeT k p a n = a (n * p) + [p ∣ n] p ^ (k - 1) a (n / p)`.
`MathlibExt.NumberTheory.ModularForms.HeckeAlgebra` has the commutation of `U`-type operators
(`ModularForm.coeffHeckeU_comm`) and the versions of the two results below at prime indices.

## Main results

* `ModularForm.coeffHeckeT_coeffHeckeU_comm_of_coprime`: `T p` and `U q` commute for coprime
  `p`, `q`.
* `ModularForm.coeffHeckeT_comm_of_coprime`: `T p` and `T q` commute for coprime `p`, `q`.
-/

@[expose] public section

namespace ModularForm

/-- `T`- and `U`-type coefficient operators at coprime indices commute. The indices need only be
coprime: `ModularForm.coeffHeckeT_coeffHeckeU_comm` takes a prime `p ∤ q`. -/
public theorem coeffHeckeT_coeffHeckeU_comm_of_coprime (k : ℤ) {p q : ℕ} (hpq : Nat.Coprime p q)
    (a : ℕ → ℂ) :
    coeffHeckeT k p (coeffHeckeU q a) = coeffHeckeU q (coeffHeckeT k p a) := by
  funext n
  simp only [coeffHeckeT_apply, coeffHeckeU_apply]
  have hiff : p ∣ n * q ↔ p ∣ n := hpq.dvd_mul_right
  by_cases hpn : p ∣ n
  · rw [ite_eq_left hpn, ite_eq_left (hiff.mpr hpn), Nat.mul_right_comm, Nat.div_mul_right_comm hpn]
  · rw [ite_eq_right hpn, ite_eq_right (fun h => hpn (hiff.mp h)), Nat.mul_right_comm]

/-- For coprime `p`, `q`, the coefficient `coeffHeckeT k p (coeffHeckeT k q a) n` expands as
`a (n p q) + [q ∣ n] q ^ (k - 1) a (n p / q) + [p ∣ n] p ^ (k - 1) a (n q / p)
+ [p q ∣ n] p ^ (k - 1) q ^ (k - 1) a (n / (p q))`. -/
private lemma coeffHeckeT_coeffHeckeT_apply_of_coprime (k : ℤ) {p q : ℕ}
    (hpq : Nat.Coprime p q) (a : ℕ → ℂ) (n : ℕ) :
    coeffHeckeT k p (coeffHeckeT k q a) n =
      a (n * p * q) + (if q ∣ n then (q : ℂ) ^ (k - 1) * a (n * p / q) else 0) +
        (if p ∣ n then (p : ℂ) ^ (k - 1) * a (n * q / p) else 0) +
        (if p * q ∣ n then (p : ℂ) ^ (k - 1) * (q : ℂ) ^ (k - 1) * a (n / (p * q)) else 0) := by
  simp only [coeffHeckeT_apply, hpq.symm.dvd_mul_right, Nat.div_div_eq_div_mul]
  by_cases hpn : p ∣ n
  · simp only [hpn, Nat.dvd_div_iff_mul_dvd hpn, Nat.div_mul_right_comm hpn, ite_true]
    split_ifs <;> ring
  · have hpqn : ¬ p * q ∣ n := fun h => hpn (dvd_of_mul_right_dvd h)
    simp only [hpn, hpqn, ite_false]
    ring

/-- `T`-type coefficient operators at coprime indices commute. The indices need only be coprime:
`ModularForm.coeffHeckeT_comm` takes two primes. -/
public theorem coeffHeckeT_comm_of_coprime (k : ℤ) {p q : ℕ} (hpq : Nat.Coprime p q) (a : ℕ → ℂ) :
    coeffHeckeT k p (coeffHeckeT k q a) = coeffHeckeT k q (coeffHeckeT k p a) := by
  funext n
  rw [coeffHeckeT_coeffHeckeT_apply_of_coprime k hpq,
    coeffHeckeT_coeffHeckeT_apply_of_coprime k hpq.symm, Nat.mul_right_comm n p q,
    Nat.mul_comm q p, mul_comm ((q : ℂ) ^ (k - 1)) ((p : ℂ) ^ (k - 1))]
  ring

end ModularForm
