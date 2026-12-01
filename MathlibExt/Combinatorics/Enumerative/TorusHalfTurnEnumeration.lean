/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings
public import MathlibExt.Combinatorics.Enumerative.GridReflectionTilings
import MathlibExt.Combinatorics.Enumerative.SquareGridR2Odd

/-!
# Finite enumeration of shifted torus half-turn tilings

On a rectangular torus of positive side lengths, with a finite type of tile designs with
decidable equality, the sum of fixed-tiling counts for a half-turn and an arbitrary design
permutation can be computed by enumerating assignments for each shift. For a positive odd side
length $n$ and a design permutation whose square is the identity, `squareTorus_r2_odd` evaluates
this sum using the unshifted square-grid count, because every shift is twice a translation.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, pp. 1–86, equations (34) and (35)
  (p. 23), Theorem 24 (p. 15), and Theorem 38, equation (39) (p. 26).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
-/

open scoped BigOperators

namespace MetaMathlibExt

/-- **Enumerating tilings fixed by shifted torus half-turns.** For positive side lengths and a
finite type of tile designs with decidable equality, the half-turn shift sum for any design
permutation can be computed by filtering all assignments for each pair of shifts and adding
the resulting cardinalities. -/
public theorem torusShiftSum_cellR2_eq_sum_card_filter {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) :
    torusShiftSum n m (cellR2 n m) σ = ∑ a : ZMod n, ∑ b : ZMod m,
      (Finset.univ.filter fun F : ZMod n × ZMod m → T =>
        ∀ c : ZMod n × ZMod m, F (-1 - (c.1 + a), -1 - (c.2 + b)) = σ (F c)).card := by
  simp only [torusShiftSum, cellR2, fixedTilingCount]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact Fintype.card_subtype _

/-- **Fixed tilings of the odd square torus under a half-turn.** Let $n$ be an odd positive
integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with $\sigma^2 = 1$,
and write $t_1$ for the number of designs $d \in T$ with $\sigma(d) = d$. Let $S$ be the torus
shift sum of the half-turn cell map $r^2(x, y) = (-1-x, -1-y)$ on $(\mathbb{Z}/n\mathbb{Z})^2$,
that is, the sum over all shifts $(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r^2(c + (a, b))) = \sigma(F(c))$ for every cell
$c$. Then $S = n^2 \, |T|^{(n^2-1)/2} \, t_1$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 38. -/
public theorem squareTorus_r2_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hn : Odd n) :
    torusShiftSum n n (cellR2 n n) σ =
      n ^ 2 * Fintype.card T ^ ((n ^ 2 - 1) / 2) * tileFixedCount σ 1 := by
  have hunit : IsUnit (2 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.mpr hn)
  have half (x : ZMod n) : (2 : ZMod n)⁻¹ * x + (2 : ZMod n)⁻¹ * x = x := by
    rw [← two_mul, ← mul_assoc, ZMod.mul_inv_of_unit _ hunit, one_mul]
  calc
    _ = ∑ _a : ZMod n, ∑ _b : ZMod n, fixedTilingCount (cellR2 n n) σ := by
      rw [torusShiftSum_cellR2_eq_sum_card_filter]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simpa only [half] using
        card_filter_cellR2_double_shift n n ((2 : ZMod n)⁻¹ * a) ((2 : ZMod n)⁻¹ * b) σ
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        squareGrid_r2_odd n σ hσ hn, Nat.cast_id, pow_two, mul_assoc]

end MetaMathlibExt
