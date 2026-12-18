/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridSecondReflectionTilings
import MathlibExt.Combinatorics.Enumerative.RectangularTorusReflectionOdd

/-!
# The second reflection of an odd-sided torus

Transposition sends the shifted second reflection with shift $(a,b)$ to the shifted first
reflection with shift $(b,a)$. Precomposition with the coordinate swap carries the tilings
fixed at one shift to those fixed at the other, without changing the permutation of designs.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, pp. 25–26, Theorems 36 and 38.
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.html>
-/

namespace MetaMathlibExt

private theorem fixedTilingCount_shift_cellR2F_eq {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (a : ZMod n) (b : ZMod m) :
    fixedTilingCount (fun c => cellR2F n m (c.1 + a, c.2 + b)) σ =
      fixedTilingCount (fun c => cellF m n (c.1 + b, c.2 + a)) σ := by
  unfold fixedTilingCount
  refine Fintype.card_congr ((Equiv.arrowCongr (Equiv.prodComm (ZMod n) (ZMod m))
    (Equiv.refl T)).subtypeEquiv ?_)
  intro F
  constructor
  · rintro h ⟨y, x⟩
    exact h (x, y)
  · rintro h ⟨x, y⟩
    exact h (y, x)

private theorem torusShiftSum_cellR2F_eq {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) :
    torusShiftSum n m (cellR2F n m) σ = torusShiftSum m n (cellF m n) σ := by
  unfold torusShiftSum
  simp_rw [fixedTilingCount_shift_cellR2F_eq]
  exact Finset.sum_comm

/-- **Fixed points of $r^2 f$ on the rectangular torus, $m$ odd.** Let $T$ be a finite set of
tile designs, $\sigma$ a permutation of $T$ with $\sigma^2 = 1$, $n$ a positive integer and $m$ a
positive odd integer. For a shift $(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$, count the maps
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(x+a, -1-y-b) = \sigma(F(x, y))$ for all
cells $(x, y)$, and let $\mathrm{fxpt}$ be the sum of these counts over all $nm$ shifts (the
torus fixed-point count of the reflection $r^2 f$). Write $t_{\mathrm{id}} = |T|$, let
$t_{(r^2f)^d}$ be the number of designs $e \in T$ with $\sigma^d(e) = e$, and let $\varphi$ be
Euler's totient function. Then, with $d$ running over the positive divisors of $n$,
$$\mathrm{fxpt} = m \sum_{d \mid n} \varphi(d)\,
t_{\mathrm{id}}^{n(m-1)/\operatorname{lcm}(d,2)}\,t_{(r^2f)^d}^{n/d}.$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 36. -/
public theorem rectangularTorus_r2f_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hm : Odd m) :
    torusShiftSum n m (cellR2F n m) σ =
      m * ∑ d ∈ n.divisors, Nat.totient d *
        Fintype.card T ^ (n * (m - 1) / Nat.lcm d 2) *
          tileFixedCount σ d ^ (n / d) := by
  rw [torusShiftSum_cellR2F_eq]
  simpa only [Nat.mul_comm (m - 1) n, Nat.lcm_comm 2] using
    rectangularTorus_f_odd m n σ hσ hm

/-- **Fixed tilings of the odd square torus under the reflection $r^2 f$.** Let $n$ be an odd
positive integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with
$\sigma^2 = 1$; for $k \in \mathbb{N}$ write $t_k$ for the number of designs $d \in T$ with
$\sigma^k(d) = d$, and let $\varphi$ be Euler's totient function. Let $S$ be the torus shift sum
of the cell map $g(x, y) = (x, -1-y)$ of $r^2 f$ on $(\mathbb{Z}/n\mathbb{Z})^2$, that is, the
sum over all shifts $(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(g(c + (a, b))) = \sigma(F(c))$ for every cell $c$.
Then $S = n \sum_{d \mid n} \varphi(d) \, |T|^{(n^2-n)/\operatorname{lcm}(2, d)} \, t_d^{n/d}$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 38. -/
public theorem squareTorus_r2f_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hn : Odd n) :
    torusShiftSum n n (cellR2F n n) σ =
      n * ∑ d ∈ n.divisors, Nat.totient d *
        Fintype.card T ^ ((n ^ 2 - n) / Nat.lcm 2 d) *
          tileFixedCount σ d ^ (n / d) := by
  simpa only [Nat.mul_comm n (n - 1), Nat.sub_mul, one_mul, pow_two, Nat.lcm_comm 2] using
    rectangularTorus_r2f_odd n n σ hσ hn

end MetaMathlibExt
