/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RectangularGridHalfTurnOdd
import Mathlib.Tactic.LinearCombination

/-!
# Half-turn fixed tilings of odd-by-odd rectangular tori

On a torus with two odd sides, every shift followed by a half-turn is conjugate to the
unshifted half-turn by translation by half the shift. Each shift therefore contributes the
odd-area rectangular-grid count.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 35, equation (32b) (p. 23),
  and Lemma 25 (p. 16). <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
* The translation argument uses the same reindexing of fixed tilings as the proof of
  `cylinder_r2_odd_odd`.
-/

namespace MetaMathlibExt

private theorem exists_half_shift (k : ℕ) [NeZero k] (hk : Odd k) (a : ZMod k) :
    ∃ u : ZMod k, u + u = a := by
  obtain ⟨u, hu⟩ : ∃ u : ZMod k, u = -1 - u - (-1 - a) := by
    change Set.Nonempty {u : ZMod k | u = -1 - u - (-1 - a)}
    rw [reflection_shift_solutions_odd k (-1 - a) hk]
    exact Set.singleton_nonempty _
  exact ⟨u, by linear_combination hu⟩

private theorem fixedTilingCount_shifted_half_turn {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hn : Odd n) (hm : Odd m)
    (a : ZMod n) (b : ZMod m) :
    fixedTilingCount (fun c => cellR2 n m (c.1 + a, c.2 + b)) σ =
      fixedTilingCount (cellR2 n m) σ := by
  obtain ⟨u, hu⟩ := exists_half_shift n hn a
  obtain ⟨v, hv⟩ := exists_half_shift m hm b
  let e := (Equiv.addRight u).prodCongr (Equiv.addRight v)
  let φ (c : ZMod n × ZMod m) := cellR2 n m (c.1 + a, c.2 + b)
  have he (c) : e (φ c) = cellR2 n m (e c) := by
    apply Prod.ext
    · change -1 - (c.1 + a) + u = -1 - (c.1 + u)
      linear_combination hu
    · change -1 - (c.2 + b) + v = -1 - (c.2 + v)
      linear_combination hv
  -- Precompose an unshifted fixed tiling with the translation to obtain a shifted one.
  let reindex : {F : ZMod n × ZMod m → T // ∀ c, F (cellR2 n m c) = σ (F c)} ≃
      {F : ZMod n × ZMod m → T // ∀ c, F (φ c) = σ (F c)} :=
    (e.symm.arrowCongr (Equiv.refl T)).subtypeEquiv fun F => by
      change (∀ c, F (cellR2 n m c) = σ (F c)) ↔ ∀ c, F (e (φ c)) = σ (F (e c))
      simp only [he]
      exact e.surjective.forall
  exact Fintype.card_congr reindex.symm

/-- **Half-turn fixed points on the rectangular torus, both sides odd.** Let $T$ be a finite
set of tile designs, $\sigma$ a permutation of $T$ with $\sigma^2 = 1$, and $n, m$ positive odd
integers. For a shift $(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$, count the maps
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(-1-x-a, -1-y-b) = \sigma(F(x, y))$ for all
cells $(x, y)$, and let $\mathrm{fxpt}$ be the sum of these counts over all $nm$ shifts (the
torus fixed-point count of the half-turn $r^2$). Write $t_{\mathrm{id}} = |T|$ and let
$t_{r^2}$ be the number of designs $d \in T$ with $\sigma(d) = d$. Then
$$\mathrm{fxpt} = nm\,t_{\mathrm{id}}^{(nm-1)/2}\,t_{r^2}.$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 35. -/
public theorem rectangularTorus_r2_odd_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hn : Odd n) (hm : Odd m) :
    torusShiftSum n m (cellR2 n m) σ =
      n * m * Fintype.card T ^ ((n * m - 1) / 2) * tileFixedCount σ 1 := by
  rw [torusShiftSum]
  simp_rw [fixedTilingCount_shifted_half_turn n m σ hn hm,
    rectangularGrid_r2_odd n m σ hσ (hn.mul hm)]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, Nat.nsmul_eq_mul, mul_assoc]

end MetaMathlibExt
