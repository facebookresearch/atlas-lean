/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.Algebraic.MatrixMultiplicationExponent

@[expose] public section

set_option autoImplicit false

namespace Cslib.CoppersmithWinogradWanted

open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent
open scoped BigOperators TensorProduct

universe u

/-- **The Coppersmith–Winograd tensor and its six constituents.** For every field `F` and
integer `q ≥ 1`, there is a tensor in three copies of `F^(q+2)` with the displayed
standard-basis formula. Partition each coordinate set into `{0}`, `{1, …, q}` and `{q+1}`,
labeled `0`, `1` and `2`. The restrictions to blocks `(0,1,1)`, `(1,0,1)` and `(1,1,0)`
are the matrix multiplication tensors `⟨1,1,q⟩`, `⟨q,1,1⟩` and `⟨1,q,1⟩` after the
explicit coordinate relabelings below. The restrictions to `(0,0,2)`, `(0,2,0)` and
`(2,0,0)` are `⟨1,1,1⟩`. All other blocks vanish: these are exactly the block triples
whose labels sum to two. A middle coordinate `i : Fin q` denotes basis index `i+1`.

Source: D. Coppersmith and S. Winograd, "Matrix multiplication via arithmetic
progressions", *Journal of Symbolic Computation* 9 (1990), 251–280, §7, equation (10).
-/
theorem_wanted coppersmithWinogradTensor (F : Type u) [Field F] (q : ℕ) (hq : 1 ≤ q) :
    ∃ T : TrilinearTensor F (Fin (q + 2)) (Fin (q + 2)) (Fin (q + 2)),
      (let e (i : Fin (q + 2)) : Fin (q + 2) → F := Pi.single i 1
       T = (∑ i : Fin q,
          (((e 0 ⊗ₜ[F] e i.castSucc.succ) ⊗ₜ[F] e i.castSucc.succ) +
          ((e i.castSucc.succ ⊗ₜ[F] e 0) ⊗ₜ[F] e i.castSucc.succ) +
          ((e i.castSucc.succ ⊗ₜ[F] e i.castSucc.succ) ⊗ₜ[F] e 0))) +
        ((e 0 ⊗ₜ[F] e 0) ⊗ₜ[F] e (Fin.last (q + 1))) +
        ((e 0 ⊗ₜ[F] e (Fin.last (q + 1))) ⊗ₜ[F] e 0) +
        ((e (Fin.last (q + 1)) ⊗ₜ[F] e 0) ⊗ₜ[F] e 0)) ∧
      (let C := trilinearTensorCoefficients F _ _ _ T
       (∀ j k : Fin q, C 0 j.castSucc.succ k.castSucc.succ =
          matrixMultiplicationTensor F 1 1 q (0, 0) (0, j) (k, 0)) ∧
       (∀ j k : Fin q, C j.castSucc.succ 0 k.castSucc.succ =
          matrixMultiplicationTensor F q 1 1 (j, 0) (0, 0) (0, k)) ∧
       (∀ j k : Fin q, C j.castSucc.succ k.castSucc.succ 0 =
          matrixMultiplicationTensor F 1 q 1 (0, j) (k, 0) (0, 0)) ∧
       C 0 0 (Fin.last (q + 1)) =
          matrixMultiplicationTensor F 1 1 1 (0, 0) (0, 0) (0, 0) ∧
       C 0 (Fin.last (q + 1)) 0 =
          matrixMultiplicationTensor F 1 1 1 (0, 0) (0, 0) (0, 0) ∧
       C (Fin.last (q + 1)) 0 0 =
          matrixMultiplicationTensor F 1 1 1 (0, 0) (0, 0) (0, 0) ∧
       (∀ a b c : Fin (q + 2),
          let block (i : Fin (q + 2)) : ℕ :=
            if i = 0 then 0 else if i = Fin.last (q + 1) then 2 else 1
          block a + block b + block c ≠ 2 → C a b c = 0))

end Cslib.CoppersmithWinogradWanted
