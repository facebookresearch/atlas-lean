/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ModularForms/MultipliableLemmas.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.QSeries`; adapted the proofs to the current Mathlib API; derived the eta-product
multipliability from Mathlib's `ModularForm.multipliable_one_sub_pow`, dropped the nonvanishing
lemma (Mathlib's `ModularForm.one_sub_eta_q_ne_zero`) and renamed the lemmas in snake case.
-/

module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import MathlibExt.NumberTheory.ModularForms.QSeries.SummablePNat

/-!
# Multipliability of the eta and delta product factors

For `z ∈ ℍ`, the factors `1 - exp (2πinz)` of the eta product, and their 24th powers (the delta
product), form multipliable families.

## Main statements
* `multipliable_one_sub_cexp`
* `multipliable_one_sub_cexp_pow_pnat`
-/

namespace MathlibExt.QSeries

open scoped BigOperators Real
open UpperHalfPlane Complex

/-- For `z ∈ ℍ`, the eta product factors `1 - exp (2πi(n+1)z)`, `n : ℕ`, are multipliable.
This is Mathlib's `ModularForm.multipliable_one_sub_pow` at `q = exp (2πiz)`. -/
public lemma multipliable_one_sub_cexp (z : ℍ) :
    Multipliable (fun (n : ℕ) => (1 - cexp (2 * π * Complex.I * (n + 1) * z))) :=
  (ModularForm.multipliable_one_sub_pow (norm_exp_two_pi_I_lt_one z)).congr fun n => by
    rw [← ModularForm.eta_q_eq_pow, ModularForm.eta_q_eq_cexp]

/-- For `z ∈ ℍ`, the eta product factors `1 - exp (2πinz)`, `n : ℕ+`, are multipliable. -/
public lemma multipliable_one_sub_cexp_pnat (z : ℍ) :
    Multipliable (fun (n : ℕ+) => (1 - cexp (2 * π * Complex.I * n * z))) := by
  refine (multipliable_pnat_iff_multipliable_succ
    (f := fun n : ℕ ↦ (1 - cexp (2 * π * Complex.I * n * z)))).2 ?_
  simpa using multipliable_one_sub_cexp z

/-- For `z ∈ ℍ`, the delta product factors `(1 - exp (2πinz)) ^ 24`, `n : ℕ+`, are
multipliable. -/
public lemma multipliable_one_sub_cexp_pow_pnat (z : ℍ) :
    Multipliable (fun (n : ℕ+) => (1 - cexp (2 * π * Complex.I * n * z)) ^ 24) :=
  (multipliable_one_sub_cexp_pnat z).map (g := powMonoidHom 24) (hg := continuous_pow 24)

end MathlibExt.QSeries
