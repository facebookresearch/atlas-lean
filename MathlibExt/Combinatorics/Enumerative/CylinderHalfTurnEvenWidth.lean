/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RectangularTorusHalfTurnEvenOdd
import Mathlib.Tactic.LinearCombination

/-!
# Half-turn fixed tilings of even-width, odd-height cylinders

On a torus of odd height, translating vertically by half the vertical shift conjugates a
shifted half-turn to one with only the horizontal shift. Each horizontal shift therefore
contributes the same count for every vertical shift, so the cylinder count follows from the
torus count by cancelling the height.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 29, equation (22b)
  (pp. 18–19), and Lemma 25 (pp. 16–17).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
* The vertical translation argument adapts the horizontal one in
  `MathlibExt.Combinatorics.Enumerative.CylinderHalfTurnOdd` and uses the torus count in
  `MathlibExt.Combinatorics.Enumerative.RectangularTorusHalfTurnEvenOdd`.
-/

namespace MetaMathlibExt

private theorem fixedTilingCount_halfTurn_vertical_shift {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hm : Odd m)
    (a : ZMod n) (b : ZMod m) :
    fixedTilingCount (fun c => cellR2 n m (c.1 + a, c.2 + b)) σ =
      fixedTilingCount (fun c => cellR2 n m (c.1 + a, c.2)) σ := by
  obtain ⟨d, hd⟩ : ∃ d : ZMod m, d = -1 - d - (-1 - b) := by
    change Set.Nonempty {d : ZMod m | d = -1 - d - (-1 - b)}
    rw [reflection_shift_solutions_odd m (-1 - b) hm]
    exact Set.singleton_nonempty _
  have hdb : d + d = b := by linear_combination hd
  let e : ZMod n × ZMod m ≃ ZMod n × ZMod m := (Equiv.refl _).prodCongr (Equiv.addRight d)
  let φ (c : ZMod n × ZMod m) := cellR2 n m (c.1 + a, c.2 + b)
  let ψ (c : ZMod n × ZMod m) := cellR2 n m (c.1 + a, c.2)
  have he (c : ZMod n × ZMod m) : e (φ c) = ψ (e c) := by
    apply Prod.ext
    · rfl
    · change -1 - (c.2 + b) + d = -1 - (c.2 + d)
      linear_combination hdb
  -- Precompose a cylinder-fixed tiling with the translation to obtain a torus-fixed one.
  let reindex : {F : ZMod n × ZMod m → T // ∀ c, F (ψ c) = σ (F c)} ≃
      {F : ZMod n × ZMod m → T // ∀ c, F (φ c) = σ (F c)} :=
    (e.symm.arrowCongr (Equiv.refl T)).subtypeEquiv fun F => by
      change (∀ c, F (ψ c) = σ (F c)) ↔ ∀ c, F (e (φ c)) = σ (F (e c))
      simp only [he]
      exact e.surjective.forall
  exact Fintype.card_congr reindex.symm

private theorem torusShiftSum_halfTurn_eq_mul_cylinderShiftSum {T : Type*}
    [Fintype T] [DecidableEq T] (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T)
    (hm : Odd m) :
    torusShiftSum n m (cellR2 n m) σ = m * cylinderShiftSum n m (cellR2 n m) σ := by
  rw [torusShiftSum, cylinderShiftSum]
  simp_rw [fixedTilingCount_halfTurn_vertical_shift n m σ hm]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, Nat.nsmul_eq_mul, Finset.mul_sum]

/-- **Cylinder fixed-tiling count for the half-turn when $m$ is odd and $n$ is even.** Let $T$ be
a finite set of tile designs, let $n, m \ge 1$ with $m$ odd and $n$ even, and let $\sigma$ be a
permutation of $T$ with $\sigma^2 = 1$. Let $r^2$ be the cell map
$(x, y) \mapsto (-1 - x, -1 - y)$ of $\mathbb{Z}/n \times \mathbb{Z}/m$, and let $t$ be the
number of designs fixed by $\sigma$. Then twice the cylinder shift sum of $r^2$ and $\sigma$
equals $n \left(|T|^{nm/2} + |T|^{(nm - 2)/2}\, t^2\right)$.

The identity is stated after multiplying by $2$, so that it involves no fractions.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 29. -/
public theorem cylinder_r2_m_odd_n_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hm : Odd m) (hn : Even n) :
    2 * cylinderShiftSum n m (cellR2 n m) σ =
      n * (Fintype.card T ^ (n * m / 2) +
        Fintype.card T ^ ((n * m - 2) / 2) * tileFixedCount σ 1 ^ 2) := by
  rw [show (n * m - 2) / 2 = n * m / 2 - 1 by omega]
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos m)
  calc
    _ = 2 * torusShiftSum n m (cellR2 n m) σ := by
      rw [torusShiftSum_halfTurn_eq_mul_cylinderShiftSum n m σ hm]
      ac_rfl
    _ = _ := by
      rw [rectangularTorus_r2_even_odd n m σ hσ hn hm]
      ac_rfl

end MetaMathlibExt
