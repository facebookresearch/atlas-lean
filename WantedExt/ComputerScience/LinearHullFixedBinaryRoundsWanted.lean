/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.SignedMaskCorrelationMatrixComposition
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn

/-!
# Linear hull for fixed binary rounds

The finite-round trail expansion of signed mask-correlation matrices.
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Crypto.SymmetricKey.MaskCorrelation

/-- **Linear hull for fixed binary rounds.** Let `n, r ≥ 1` and let `R₁, …, Rᵣ` be fixed
permutations of the binary cube. For arbitrary endpoint masks, the signed rational correlation
of `Rᵣ ∘ ⋯ ∘ R₁` is the sum over every internal mask sequence of the products of the signed
round correlations. Input masks index the first matrix argument and output masks the second.
Zero masks are included. For `r = 1`, there is one empty internal sequence and one term.
Any key additions are part of the fixed maps; no expectation over keys is taken.

`List.ofFn R` lists the rounds in execution order, and its left fold applies them in that order.
`Fin.cons` and `Fin.snoc` attach the endpoint masks to each internal sequence.

Sources: J. Daemen, R. Govaerts and J. Vandewalle, “Correlation Matrices”, §§6.1–6.3,
equations (26)–(31), https://doi.org/10.1007/3-540-60590-8_21;
J. Daemen, *Cipher and Hash Function Design*, §5.5.1, “Fixed key”, equations (5.53)–(5.56),
https://cs.ru.nl/~joan/papers/JDA_Thesis_1995.pdf. -/
theorem_wanted linearHullFixedBinaryRounds (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (R : Fin r → Equiv.Perm (Fin n → Bool)) (u₀ uᵣ : Fin n → Bool) :
    correlationMatrix (fun x => (List.ofFn R).foldl (fun y round => round y) x) u₀ uᵣ =
      ∑ trail : Fin (r - 1) → (Fin n → Bool),
        let masks : Fin (r - 1 + 1 + 1) → (Fin n → Bool) :=
          Fin.cons u₀ (Fin.snoc trail uᵣ)
        ∏ i : Fin r,
          let j := Fin.cast (Nat.sub_add_cancel hr).symm i
          correlationMatrix (R i) (masks j.castSucc) (masks j.succ)

end Cslib.Crypto.SymmetricKey.MaskCorrelation

end
