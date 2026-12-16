/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Complex.Basic

/-!
# Generalized diagonals specified by a unimodular matrix

For a formal power series `H` in the variables `x₁, …, x_d, y` and a `d × d` matrix `M` with
nonnegative integer entries and determinant `±1`, the `M`-diagonal of `H` is the series in
`x₁, …, x_d` whose coefficient at `xʳ` is the coefficient of `H` at `xᵏ yᵏᵈ`, where `k = M r`.

## Main definitions

* `WantedExt.Combinatorics.UnimodularMatrixDiagonalWanted.mDiagonal`: the `M`-diagonal, with its
  coefficient formula.

## Implementation notes

The series is given by its coefficients: its coefficient at `r` is the coefficient of `H` at the
exponent vector `(M r, (M r)_d)`, read in `ℕ` through `Int.toNat`, which is exact because the
entries of `M` are nonnegative. The construction uses neither the determinant condition nor the
nonnegativity of the entries; the statement keeps both.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
  (§2.1, p. 33, and Definition 2.40, p. 66)][pemantle2024acsv]
-/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.Combinatorics.UnimodularMatrixDiagonalWanted

-- The last of `d ≥ 1` indices.
@[nolint docBlame]
def lastIdx {d : ℕ} (hd : 1 ≤ d) : Fin d := ⟨d - 1, by omega⟩

/-- **Generalized diagonal specified by a unimodular matrix**

Let $d\ge 1$ and let $H$ be a formal power series over $\mathbb C$ in $d+1$ variables.
Write $h_{\boldsymbol k,j}$ for the coefficient of $\boldsymbol x^{\boldsymbol k}y^j$ in $H$.
Let $M$ be an integer $d\times d$ matrix with determinant $\pm1$ and nonnegative entries.
For each column vector $\boldsymbol r\in\mathbb N^d$, put $\boldsymbol k=M\boldsymbol r$.
The $M$-diagonal of $H$ is the $d$-variable series whose coefficient at
$\boldsymbol x^{\boldsymbol r}$ is $h_{\boldsymbol k,k_d}$.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several
Variables*, expanded 2nd ed., Cambridge University Press, 2024, §2.1, p. 33 (coefficient field),
and Definition 2.40, p. 66, https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=66 -/
noncomputable def mDiagonal {d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℤ)
    (hMdet : M.det = 1 ∨ M.det = -1)
    (hMnonneg : ∀ i j, 0 ≤ M i j)
    (H : MvPowerSeries (Fin d ⊕ Unit) ℂ) :
    { G : MvPowerSeries (Fin d) ℂ //
      ∀ r : Fin d → ℕ,
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm r) G =
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm
            (Sum.elim (fun i => ((M.mulVec fun j => (r j : ℤ)) i).toNat)
              (fun _ : Unit => ((M.mulVec fun j => (r j : ℤ)) (lastIdx hd)).toNat))) H } :=
  ⟨fun s => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm
      (Sum.elim (fun i => ((M.mulVec fun j => (s j : ℤ)) i).toNat)
        (fun _ : Unit => ((M.mulVec fun j => (s j : ℤ)) (lastIdx hd)).toNat))) H,
    have _ := hMdet
    have _ := hMnonneg
    fun _ => rfl⟩

end WantedExt.Combinatorics.UnimodularMatrixDiagonalWanted
