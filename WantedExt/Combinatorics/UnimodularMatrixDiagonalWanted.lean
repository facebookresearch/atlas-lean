/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

@[expose] public section

namespace WantedExt.Combinatorics.UnimodularMatrixDiagonalWanted

def lastIdx {d : ℕ} (hd : 1 ≤ d) : Fin d := ⟨d - 1, by omega⟩

/-- **Generalized diagonal specified by a unimodular matrix** (Robin Pemantle, Mark C. Wilson
and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge
University Press, 2024, §2.1, p. 33 (coefficient field) and Definition 2.40, p. 66,
https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=66). Let $d \ge 1$ and let
$H(\boldsymbol{x}, y) = \sum_{(\boldsymbol{k}, j) \in \mathbb{N}^d \times \mathbb{N}}
h_{\boldsymbol{k}, j} \boldsymbol{x}^{\boldsymbol{k}} y^j$ be a formal power series over
$\mathbb{C}$. Let $M$ be a $d \times d$ integer matrix with $\det M = 1$ or $\det M = -1$
(unimodular) and all entries nonnegative. Treating multi-indices as column vectors, the
$M$-diagonal of $H$ is the $d$-variable series $G$ with coefficient $h_{\boldsymbol{k}, k_d}$
at $\boldsymbol{x}^{\boldsymbol{r}}$ for each $\boldsymbol{r} \in \mathbb{N}^d$, where
$\boldsymbol{k} = M\boldsymbol{r}$; the nonnegative entries keep $M\boldsymbol{r}$ in
$\mathbb{N}^d$. -/
public def_wanted mDiagonal {d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℤ)
    (hMdet : M.det = 1 ∨ M.det = -1)
    (hMnonneg : ∀ i j, 0 ≤ M i j)
    (H : MvPowerSeries (Fin d ⊕ Unit) ℂ) :
    { G : MvPowerSeries (Fin d) ℂ //
      ∀ r : Fin d → ℕ,
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm r) G =
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm
            (Sum.elim (fun i => ((M.mulVec fun j => (r j : ℤ)) i).toNat)
              (fun _ : Unit => ((M.mulVec fun j => (r j : ℤ)) (lastIdx hd)).toNat))) H }

end WantedExt.Combinatorics.UnimodularMatrixDiagonalWanted
