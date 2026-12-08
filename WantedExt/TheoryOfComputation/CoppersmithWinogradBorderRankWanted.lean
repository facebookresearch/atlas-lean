/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.Algebraic.CoppersmithWinograd
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

set_option autoImplicit false

namespace Cslib.CoppersmithWinogradBorderRankWanted

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

universe u v w x

/-- **Trilinear border rank at most `r`.** Let `F` be a field and `T : A → B → C → F` a
coefficient array. Then `T` has trilinear border rank at most `r` when there are a natural
number `h` and an array `S : A → B → C → F[ε]` of trilinear rank at most `r` over the
polynomial ring such that, for every `a`, `b` and `c`, the coefficients of `S a b c` vanish
below order `h` and the order-`h` coefficient equals `T a b c`. This is the `ε`-formalism for
border rank over an arbitrary field. -/
def HasTrilinearBorderRankAtMost {F : Type u} {A : Type v} {B : Type w} {C : Type x}
    [Field F] (T : A → B → C → F) (r : ℕ) : Prop :=
  ∃ h : ℕ, ∃ S : A → B → C → Polynomial F,
    HasTrilinearRankAtMost S r ∧
      ∀ a b c, (∀ i < h, (S a b c).coeff i = 0) ∧ (S a b c).coeff h = T a b c

/-- **Tensor border rank at most `r`.** Let `F` be a field, let `A` and `C` be finite types,
and let `T` be a trilinear tensor over `F` indexed by `A`, `B` and `C`. Then `T` has tensor
border rank at most `r` when its coefficient array has trilinear border rank at most `r`. -/
def HasTensorBorderRankAtMost {F : Type u} {A : Type v} {B : Type w} {C : Type x}
    [Field F] [Fintype A] [Fintype C] (T : TrilinearTensor F A B C) (r : ℕ) : Prop :=
  HasTrilinearBorderRankAtMost (trilinearTensorCoefficients F A B C T) r

/-- **Concise trilinear tensor.** Let `F` be a field and `T` a trilinear tensor over `F`
indexed by `Fin (q + 2)` in each factor, with coefficient array `t`. Then `T` is concise when
each of its three flattenings has full rank `q + 2`: the matrices over `F` with entries
`t a b c` read with rows indexed by one factor and columns by the product of the other two
factors. Equivalently, `T` is contained in no proper subspace in any factor. -/
def IsConcise {F : Type u} [Field F] {q : ℕ}
    (T : TrilinearTensor F (Fin (q + 2)) (Fin (q + 2)) (Fin (q + 2))) : Prop :=
  let t := trilinearTensorCoefficients F _ _ _ T
  Matrix.rank (fun (a : Fin (q + 2)) (bc : Fin (q + 2) × Fin (q + 2)) => t a bc.1 bc.2) =
    q + 2 ∧
  Matrix.rank (fun (b : Fin (q + 2)) (ac : Fin (q + 2) × Fin (q + 2)) => t ac.1 b ac.2) =
    q + 2 ∧
  Matrix.rank (fun (c : Fin (q + 2)) (ab : Fin (q + 2) × Fin (q + 2)) => t ab.1 ab.2 c) =
    q + 2

/-- **The Coppersmith–Winograd tensor has border rank `q + 2`.** For every field `F` and
every positive integer `q`, the Coppersmith–Winograd tensor `CW_q` over `F` has tensor border
rank at most `q + 2` (it is a limit of tensors of rank `q + 2`). Moreover, no concise tensor
in `(F^{q+2})^{⊗ 3}` has border rank less than `q + 2`: every concise trilinear tensor indexed
by `Fin (q + 2)` in each factor has tensor border rank not at most `q + 1`. The tensor `CW_q`
itself is concise, and in particular its tensor border rank is not at most `q + 1`.

Source: D. Coppersmith and S. Winograd, *Matrix multiplication via arithmetic progressions*,
Journal of Symbolic Computation 9 (1990), 251–280. -/
theorem_wanted coppersmith_winograd_border_rank :
    ∀ (F : Type u) [Field F] (q : ℕ) (hq : 0 < q),
      HasTensorBorderRankAtMost (coppersmithWinogradTensor F q hq) (q + 2) ∧
        ¬ HasTensorBorderRankAtMost (coppersmithWinogradTensor F q hq) (q + 1) ∧
        (∀ T : TrilinearTensor F (Fin (q + 2)) (Fin (q + 2)) (Fin (q + 2)),
          IsConcise T → ¬ HasTensorBorderRankAtMost T (q + 1)) ∧
        IsConcise (coppersmithWinogradTensor F q hq)

end Cslib.CoppersmithWinogradBorderRankWanted
