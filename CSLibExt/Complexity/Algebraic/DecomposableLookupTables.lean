/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.MultilinearExtension
public import CSLibExt.Complexity.Algebraic.ArithmeticCircuit
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Decomposable lookup tables

The field-valued multilinear extension of a table on `{0, 1} ^ m`, and `c`-decomposability of a
family of lookup tables into `k` small subtables, as in the Lasso and Jolt lookup arguments.

Sources: S. Setty, J. Thaler and R. Wahby, "Unlocking the Lookup Singularity with Lasso",
EUROCRYPT (2024), IACR ePrint 2023/1216; A. Arun, S. Setty and J. Thaler, "Jolt: SNARKs for
Virtual Machines via Lookups", EUROCRYPT (2024), IACR ePrint 2023/1217.
-/

@[expose] public section

namespace Cslib.Complexity.DecomposableLookupTables

open Cslib.Complexity.Algebraic

/-- The field-valued multilinear extension obtained by linearly combining the Boolean
singleton indicators using the existing Boolean multilinear extension. -/
noncomputable def tableMultilinearExt {F : Type*} [Field F] {m : ℕ}
    (T : (Fin m → Bool) → F) (x : Fin m → F) : F :=
  ∑ a : Fin m → Bool, T a *
    MetaMathlibExt.Complexity.KeyTheorems.Algebrization.multilinearExt
      (fun b => decide (b = a)) x

/-- **Decomposability of lookup-table families into small subtables.** For fixed `c > 0` and `k`, a
family of tables `T m` of size `N = 2^(c*m)` is `c`-decomposable with `k` subtables when each `T m`
can be reconstructed from `k` tables of size `2^m = N^(1/c)` by a multilinear polynomial in `k`
variables of total degree at most `k`, using fixed chunk assignments for that size, and each
subtable's multilinear extension can be evaluated in `O(log N)` scalar operations.

Indices are `c` chunks of `m` bits. The runtime clause is interpreted for a
size family: constants `C` and `D` may depend on the field, `c`, `k` and the family,
but are independent of `m`, the subtable and the evaluation point. Circuit size
counts additions, subtractions and multiplications; constants and input access
are free, and circuit construction and bit operations are outside this model.
Circuits may depend on the size and subtable, but not on the evaluation point.
The additive constant includes `m = 0` (`N = 1`); `c = 0` is excluded.

Sources: S. Setty, J. Thaler and R. Wahby, "Unlocking the Lookup Singularity with
Lasso", EUROCRYPT (2024), IACR ePrint 2023/1216; A. Arun, S. Setty and J. Thaler,
"Jolt: SNARKs for Virtual Machines via Lookups", EUROCRYPT (2024), IACR ePrint
2023/1217. -/
def cDecomposable (F : Type*) [Field F] (c k : ℕ) :
    { P : (∀ m : ℕ, (Fin c → Fin m → Bool) → F) → Prop //
      ∀ T, P T ↔ 0 < c ∧
        ∃ (S : ∀ m : ℕ, Fin k → (Fin m → Bool) → F)
          (E : ∀ m : ℕ, Fin k → ArithmeticCircuit F (Fin m) Unit)
          (g : ℕ → MvPolynomial (Fin k) F)
          (chunk : ℕ → Fin k → Fin c) (C D : ℕ),
          (∀ (m : ℕ) (j : Fin k) (x : Fin m → F),
            (E m j).evaluate x () = tableMultilinearExt (S m j) x) ∧
          (∀ (m : ℕ) (j : Fin k), (E m j).size ≤ C * (c * m) + D) ∧
          (∀ (m : ℕ) (j : Fin k), (g m).degreeOf j ≤ 1) ∧
          (∀ m : ℕ, (g m).totalDegree ≤ k) ∧
          (∀ (m : ℕ) (r : Fin c → Fin m → Bool),
            T m r = MvPolynomial.eval (fun j => S m j (r (chunk m j))) (g m)) } :=
  ⟨_, fun _ => Iff.rfl⟩

end Cslib.Complexity.DecomposableLookupTables

end
