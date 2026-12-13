/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

@[expose] public section

namespace WantedExt.Combinatorics.MultiplicativeVonStaudtBlockRankWanted

def blockMat {F : Type*} [Field F] {c : ℕ}
    (A B C : Matrix (Fin c) (Fin c) F) :
    Matrix (Fin c ⊕ Fin c ⊕ Fin c) (Fin c ⊕ Fin c ⊕ Fin c) F :=
  Matrix.of fun r k =>
    match r, k with
    | Sum.inl a, Sum.inl b => (-1 : Matrix (Fin c) (Fin c) F) a b
    | Sum.inl _, Sum.inr (Sum.inl _) => 0
    | Sum.inl a, Sum.inr (Sum.inr b) => C a b
    | Sum.inr (Sum.inl a), Sum.inl b => A a b
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => (-1 : Matrix (Fin c) (Fin c) F) a b
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inr _), Sum.inl _ => 0
    | Sum.inr (Sum.inr a), Sum.inr (Sum.inl b) => B a b
    | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => (-1 : Matrix (Fin c) (Fin c) F) a b

/-- **Block rank in the multiplicative von Staudt construction** (Kühne–Yashfe, Lemma 3.6(b)).
Let $F$ be a field, $c \ge 1$, and $A, B, C$ be $c \times c$ matrices over $F$.
With $I_c$ the identity matrix, the $3c \times 3c$ block matrix with block rows
$(-I_c, 0, C)$, $(A, -I_c, 0)$ and $(0, B, -I_c)$ has rank
$2c + \operatorname{rank}(BAC - I_c)$; hence its column span has dimension $2c$
exactly when $BAC = I_c$.

Source: L. Kühne and G. Yashfe, *Representability of matroids by $c$-arrangements is
undecidable*, Israel J. Math. 252 (2022), 95–147, Lemma 3.6(b) (arXiv:1912.06123v2),
doi:10.1007/s11856-022-2345-z. -/
public theorem_wanted blockRank_eq (F : Type*) [Field F] (c : ℕ) (hc : 1 ≤ c)
    (A B C : Matrix (Fin c) (Fin c) F) :
    Matrix.rank (blockMat A B C) = 2 * c + Matrix.rank (B * A * C - 1) ∧
    (Matrix.rank (blockMat A B C) = 2 * c ↔ B * A * C = 1)

end WantedExt.Combinatorics.MultiplicativeVonStaudtBlockRankWanted
