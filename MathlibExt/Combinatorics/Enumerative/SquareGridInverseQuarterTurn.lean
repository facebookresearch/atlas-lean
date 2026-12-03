/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SquareGridQuarterTurnOdd
import MathlibExt.Combinatorics.Enumerative.SquareTorusQuarterTurnEven

/-!
# Tilings fixed by the inverse quarter-turn of an even square grid

For an even positive side length `n` and a permutation `σ` of a finite set `T` of designs
with `σ ^ 4 = 1`, the inverse quarter-turn fixes `|T| ^ (n ^ 2 / 4)` tilings.
The coordinate swap conjugates the inverse quarter-turn to the forward quarter-turn.
The forward count is the zero-shift case of the even square-torus formula.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24, equation (11) (pp. 15–16).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
* The zero-shift count is `MetaMathlibExt.fixedTilingCount_shiftedQuarterTurn_even` in
  `MathlibExt.Combinatorics.Enumerative.SquareTorusQuarterTurnEven`; the coordinate swap is also
  used by `MetaMathlibExt.squareGrid_r3_odd` in `SquareGridQuarterTurnOdd`.
-/

namespace MetaMathlibExt

/-- **Square-grid tilings fixed by the rotation $r^3$, even $n$.** Let $n$ be an even positive
integer, let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^4 = 1$. Let $r^3$ be the cell map $(x, y) \mapsto (y, -1-x)$ of the $n \times n$ grid
$(\mathbb{Z}/n\mathbb{Z})^2$. Then the number of tilings $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$
with $F(r^3(c)) = \sigma(F(c))$ for every cell $c$ equals $|T|^{n^2/4}$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_r3_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (heven : Even n) :
    fixedTilingCount (cellR3 n) σ = Fintype.card T ^ (n ^ 2 / 4) := by
  calc
    fixedTilingCount (cellR3 n) σ = fixedTilingCount (cellR n) σ :=
      fixedTilingCount_congr (fixedTilingsCongr (Equiv.prodComm (ZMod n) (ZMod n))
        (cellR3 n) (cellR n) (prodComm_cellR3 n) σ)
    _ = _ := by
      simpa only [add_zero, ZMod.val_zero, Nat.not_odd_zero, ↓reduceIte] using
        fixedTilingCount_shiftedQuarterTurn_even n heven 0 0 σ hσ

end MetaMathlibExt
