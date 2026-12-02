/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings

/-!
# Square-grid tilings fixed by a quarter-turn for even side length

On the square grid of positive even side length `n`, the four rotations of the lower-left
quadrant partition the grid. A quarter-turn invariant tiling with a design permutation `σ`
satisfying `σ ^ 4 = 1` is determined by the choice of one design in each of the `(n / 2) ^ 2`
orbit representatives in that quadrant.

## References

* Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24, Equation (11), pp. 15–16.
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.html>
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Cell map of the quarter-turn r.** For a natural number $n$, the quarter-turn $r$ acts on the
pairs $(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (for $n \ge 1$, the cells
of the $n \times n$ grid) by $(x, y) \mapsto (-1 - y, x)$, that is,
$(x, y) \mapsto (n - 1 - y, x)$ modulo $n$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Setting. -/
public def cellR (n : ℕ) (c : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (-1 - c.2, c.1)

/-- **Coordinates of a quarter-turn.** The column becomes `-1 - y` and the row becomes `x`. -/
public theorem cellR_apply (n : ℕ) (x y : ZMod n) : cellR n (x, y) = (-1 - y, x) := rfl

end

/-- **Square-grid tilings fixed by the quarter-turn for even $n$.** Let $n$ be an even positive
integer, let $T$ be a finite set and let $\sigma$ be a permutation of $T$ with $\sigma^4 = 1$.
Let $r$ be the quarter-turn of the grid $(\mathbb{Z}/n\mathbb{Z})^2$ given by
$r(x, y) = (-1 - y, x)$. Then the number of maps $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with
$F(r(c)) = \sigma(F(c))$ for every cell $c$ is $|T|^{n^2/4}$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_r_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (heven : Even n) :
    fixedTilingCount (cellR n) σ = Fintype.card T ^ (n ^ 2 / 4) := by
  obtain ⟨k, hk⟩ := heven
  have hn : n = 2 * k := by omega
  clear hk
  subst n
  change fixedTilingCount (fun c : ZMod (2 * k) × ZMod (2 * k) => (-1 - c.2, c.1)) σ = _
  rw [fixedTilingCount_eq_card_filter, ← Fintype.card_subtype,
    Fintype.card_congr (quarterTurnTilingsEquiv k σ hσ),
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  congr 1
  rw [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_div_cancel_left _ (by decide : 0 < 4), sq]

end MetaMathlibExt
