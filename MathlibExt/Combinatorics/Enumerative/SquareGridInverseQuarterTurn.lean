/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings

/-!
# Tilings fixed by the inverse quarter-turn of an even square grid

For an even positive side length `n` and a permutation `σ` of a finite set `T` of designs
with `σ ^ 4 = 1`, the inverse quarter-turn fixes `|T| ^ (n ^ 2 / 4)` tilings.
Every orbit meets the lower-left quadrant exactly once. A choice of design there extends
uniquely by applying `σ` along the inverse quarter-turn orbit, or equivalently
by applying `σ⁻¹` in the forward direction.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24, equation (11) (pp. 15–16).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
* The forward orbit construction is `MetaMathlibExt.quarterTurnTilingsEquiv` in
  `MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings`.
-/

namespace MathlibExt.Combinatorics.Enumerative.SquareGridInverseQuarterTurn

open MetaMathlibExt

@[expose] public section

/-- **Cell map of the three-quarter turn r³.** For a natural number $n$, the three-quarter turn
$r^3$ acts on the pairs $(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (for
$n \ge 1$, the cells of the $n \times n$ grid) by $(x, y) \mapsto (y, -1 - x)$, that is,
$(x, y) \mapsto (y, n - 1 - x)$ modulo $n$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Setting. -/
public def cellR3 (n : ℕ) (c : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (c.2, -1 - c.1)

/-- **Coordinates of the inverse quarter-turn.** The first coordinate is the old second
coordinate, and the second is the reflection of the old first coordinate modulo `n`. -/
public theorem cellR3_apply (n : ℕ) (c : ZMod n × ZMod n) :
    cellR3 n c = (c.2, -1 - c.1) := rfl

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
  obtain ⟨k, hk⟩ := heven
  have hn : n = 2 * k := by omega
  clear hk
  subst n
  have hσinv : (σ⁻¹) ^ 4 = 1 := by rw [inv_pow, hσ, inv_one]
  -- Reading a fixed-point equation in the opposite direction inverts both actions.
  let reverse : {F : ZMod (2 * k) × ZMod (2 * k) → T //
        ∀ c, F (cellR3 (2 * k) c) = σ (F c)} ≃
      {F : ZMod (2 * k) × ZMod (2 * k) → T // ∀ c, F (-1 - c.2, c.1) = σ⁻¹ (F c)} :=
    Equiv.subtypeEquivRight fun F => by
      constructor
      · intro h c
        have hc := h (-1 - c.2, c.1)
        simp only [cellR3_apply, sub_sub_cancel] at hc
        simpa using (congrArg (fun t => σ⁻¹ t) hc).symm
      · intro h c
        have hc := h (cellR3 (2 * k) c)
        simp only [cellR3_apply, sub_sub_cancel] at hc
        simpa [cellR3_apply] using (congrArg (fun t => σ t) hc).symm
  rw [fixedTilingCount_eq_card_filter, ← Fintype.card_subtype,
    Fintype.card_congr (reverse.trans (quarterTurnTilingsEquiv k σ⁻¹ hσinv)),
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  congr 1
  rw [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_div_cancel_left _ (by decide : 0 < 4), sq]

end

end MathlibExt.Combinatorics.Enumerative.SquareGridInverseQuarterTurn
