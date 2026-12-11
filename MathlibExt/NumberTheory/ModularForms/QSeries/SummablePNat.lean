/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ModularForms/SummableLemmas/Basic.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.QSeries`; adapted the proofs to the current Mathlib API.
-/

module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.UniformConvergence

/-!
# Basic summability lemmas over `ℕ+`

Glue lemmas converting between `tsum`/`Summable` over `ℕ+` and over `ℕ`, used in modular form
`q`-expansion arguments.
-/

namespace MathlibExt.QSeries

open scoped Topology BigOperators Nat
open UpperHalfPlane Complex

/-- If `f 0 = 0`, then summability over `ℕ+` is equivalent to summability over `ℕ`. -/
public theorem nat_pos_tsum2 {α : Type _} [TopologicalSpace α] [AddCommMonoid α]
    (f : ℕ → α) (hf : f 0 = 0) : (Summable fun x : ℕ+ => f x) ↔ Summable f := by
  exact PNat.coe_injective.summable_iff (f := f) (by
    intro x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx'
    · simpa using hf
    · exact (hx ⟨⟨x, hx'⟩, rfl⟩).elim)

/-- If `f 0 = 0`, then the `tsum` over `ℕ+` agrees with the `tsum` over `ℕ`. -/
public theorem tsum_pNat {α : Type _} [AddCommGroup α] [UniformSpace α] [IsUniformAddGroup α]
    [T2Space α] [CompleteSpace α] (f : ℕ → α) (hf : f 0 = 0) : ∑' n : ℕ+, f n = ∑' n, f n := by
  by_cases hf2 : Summable f
  · simpa [hf2.tsum_eq_zero_add, hf] using tsum_pnat_eq_tsum_succ (f := f)
  have hf2' : ¬ Summable fun x : ℕ+ => f x := by simpa [nat_pos_tsum2 f hf] using hf2
  simp [tsum_eq_zero_of_not_summable hf2, tsum_eq_zero_of_not_summable hf2']

/-- Closed form for ∑ n·rⁿ over ℕ+ when ‖r‖ < 1. -/
public lemma tsum_pnat_coe_mul_geometric {r : ℝ} (hr : ‖r‖ < 1) :
    (∑' n : ℕ+, (n : ℝ) * r ^ (n : ℕ)) = r / (1 - r) ^ 2 := by
  simpa [tsum_pNat (fun n => n * r ^ n) (by simp)] using tsum_coe_mul_geometric_of_norm_lt_one hr

end MathlibExt.QSeries
