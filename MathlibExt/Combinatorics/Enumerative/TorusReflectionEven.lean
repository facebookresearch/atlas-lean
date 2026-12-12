/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RectangularTorusReflectionOdd
import Mathlib.Algebra.BigOperators.Fin

/-!
# Reflected tilings of even-width tori

For even width, half the horizontal shifts of the reflection have no fixed columns and half
have two. Apply the common per-shift count in both cases and group the vertical shifts by order.
The square formula specializes the rectangular one.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 36, Equation (36a), pp. 24–25,
  and Theorem 38, Equation (40), p. 26.
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.html>
-/

namespace MetaMathlibExt

open Finset

private theorem card_fixedColumns_even_even (n : ℕ) [NeZero n] (a : ZMod n)
    (hn : Even n) (ha : Even a.val) : Nat.card {x : ZMod n // x = -1 - x - a} = 0 := by
  change Nat.card ↥{x : ZMod n | x = -1 - x - a} = 0
  rw [Nat.card_coe_set_eq, reflection_shift_solutions_even_even n a hn ha, Set.ncard_empty]

private theorem card_fixedColumns_even_odd (n : ℕ) [NeZero n] (a : ZMod n)
    (hn : Even n) (ha : Odd a.val) : Nat.card {x : ZMod n // x = -1 - x - a} = 2 := by
  change Nat.card ↥{x : ZMod n | x = -1 - x - a} = 2
  rw [Nat.card_coe_set_eq, reflection_shift_solutions_even_odd n a hn ha]
  apply Set.ncard_pair
  let u : ℤ := (-1 - a.val) / 2
  let v : ℤ := ((n : ℤ) - 1 - a.val) / 2
  change (u : ZMod n) ≠ (v : ZMod n)
  have hn' := Nat.even_iff.mp hn
  have hgap : v - u = (n / 2 : ℕ) := by dsimp [v, u]; omega
  intro he
  have hzero : ((n / 2 : ℕ) : ZMod n) = 0 := by
    rw [← Int.cast_natCast, ← hgap, Int.cast_sub, he, sub_self]
  have hdvd := (ZMod.natCast_eq_zero_iff (n / 2) n).mp hzero
  have hpos : 0 < n / 2 := by have := NeZero.pos n; omega
  have := Nat.le_of_dvd hpos hdvd
  omega

-- Reindex horizontal shifts by the quotient and remainder of their representative modulo two.
private theorem sum_by_val_parity (n : ℕ) [NeZero n] (hn : Even n) (s₀ s₁ : ℕ) :
    (∑ a : ZMod n, if Even a.val then s₀ else s₁) = n / 2 * (s₀ + s₁) := by
  have hn' := Nat.even_iff.mp hn
  have hlt (i : Fin (n / 2)) (j : Fin 2) : 2 * i.val + j.val < n := by
    have := i.isLt
    have := j.isLt
    omega
  let e : Fin (n / 2) × Fin 2 ≃ ZMod n :=
    { toFun := fun (i, j) => (2 * i.val + j.val : ℕ)
      invFun := fun a =>
        (⟨a.val / 2, by have := ZMod.val_lt a; omega⟩, ⟨a.val % 2, Nat.mod_lt _ two_pos⟩)
      left_inv := by
        rintro ⟨i, j⟩
        have hj := j.isLt
        apply Prod.ext <;> apply Fin.ext <;> dsimp
        all_goals rw [ZMod.val_natCast_of_lt (hlt i j)]; omega
      right_inv := by
        intro a
        change ((2 * (a.val / 2) + a.val % 2 : ℕ) : ZMod n) = a
        rw [add_comm (2 * (a.val / 2)), Nat.mod_add_div, ZMod.natCast_zmod_val] }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hs (i : Fin (n / 2)) (j : Fin 2) :
      (if Even (e (i, j)).val then s₀ else s₁) = if j = 0 then s₀ else s₁ := by
    change (if Even ((2 * i.val + j.val : ℕ) : ZMod n).val then s₀ else s₁) = _
    rw [ZMod.val_natCast_of_lt (hlt i j)]
    simp only [Nat.even_iff]
    have hj := j.isLt
    have hzero : (2 * i.val + j.val) % 2 = 0 ↔ j = 0 := by
      rw [← Fin.val_eq_val]
      change (2 * i.val + j.val) % 2 = 0 ↔ j.val = 0
      omega
    simp only [hzero]
  simp_rw [hs, Fin.sum_univ_two]
  simp [smul_eq_mul]

/-- **Torus fixed-tiling sum for the reflection $f$, $n$ even.** Let $n$ and $m$ be positive
integers with $n$ even, let $T$ be a finite set of tiles, let $\sigma$ be a permutation of $T$ with
$\sigma^2 = 1$, and for $k \ge 0$ let $t_k$ be the number of tiles $d \in T$ with
$\sigma^k(d) = d$. Let $f(x, y) = (-1 - x, y)$ on $\mathbb{Z}/n \times \mathbb{Z}/m$, and for
$(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$ let $N(a, b)$ be the number of tilings
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(f(x + a, y + b)) = \sigma(F(x, y))$ for every
cell $(x, y)$. Then, with $\varphi$ Euler's totient function,
$$2 \sum_{a \in \mathbb{Z}/n} \sum_{b \in \mathbb{Z}/m} N(a, b) =
n \sum_{c \mid m} \varphi(c) \left(|T|^{nm / \operatorname{lcm}(2, c)} +
t_c^{2m/c} \, |T|^{(n-2)m / \operatorname{lcm}(2, c)}\right).$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 36. -/
public theorem rectangularTorus_f_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hn : Even n) :
    2 * torusShiftSum n m (cellF n m) σ =
      n * ∑ c ∈ m.divisors, Nat.totient c *
        (Fintype.card T ^ (n * m / Nat.lcm 2 c) +
          Fintype.card T ^ ((n - 2) * m / Nat.lcm 2 c) *
            tileFixedCount σ c ^ (2 * m / c)) := by
  let free (c : ℕ) := Fintype.card T ^ (n * m / Nat.lcm 2 c)
  let fixed (c : ℕ) := Fintype.card T ^ ((n - 2) * m / Nat.lcm 2 c) *
    tileFixedCount σ c ^ (2 * m / c)
  have hcount (a : ZMod n) (b : ZMod m) :
      Fintype.card {F : ZMod n × ZMod m → T //
        ∀ c, F (-1 - c.1 - a, c.2 + b) = σ (F c)} =
        if Even a.val then free (addOrderOf b) else fixed (addOrderOf b) := by
    split_ifs with ha
    · simpa [free] using
        torusReflection_shift_card n m σ hσ a b 0 (card_fixedColumns_even_even n a hn ha)
    · exact torusReflection_shift_card n m σ hσ a b 2
        (card_fixedColumns_even_odd n a hn (Nat.not_even_iff_odd.mp ha))
  rw [torusShiftSum_cellF_eq_sum_card, Finset.sum_comm]
  simp_rw [hcount, sum_by_val_parity n hn]
  rw [← Finset.mul_sum, ← Nat.mul_assoc, Nat.mul_comm 2 (n / 2),
    Nat.div_mul_cancel (even_iff_two_dvd.mp hn)]
  congr 1
  exact sum_zmod_addOrderOf m (fun c => free c + fixed c)

/-- **Square-torus fixed points of the reflection $f$, even $n$.** Let $n$ be an even positive
integer, let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^2 = 1$. For $k \ge 1$ let $t_k$ be the number of designs in $T$ fixed by $\sigma^k$. Let
$f$ be the cell map $(x, y) \mapsto (-1-x, y)$ of $(\mathbb{Z}/n\mathbb{Z})^2$, and let $S$ be the
sum, over all shifts $v \in (\mathbb{Z}/n\mathbb{Z})^2$, of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(f(c + v)) = \sigma(F(c))$ for every cell $c$.
Then $2S = n \sum_{d \mid n} \varphi(d) \, (a_d + b_d)$, where $d$ runs over the positive
divisors of $n$, $\varphi$ is Euler's totient function, $\ell_d = \operatorname{lcm}(2, d)$,
$a_d = |T|^{n^2/\ell_d}$ and $b_d = |T|^{(n^2-2n)/\ell_d} \, t_d^{2n/d}$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 38. -/
public theorem squareTorus_f_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hn : Even n) :
    2 * torusShiftSum n n (cellF n n) σ =
      n * ∑ d ∈ n.divisors, Nat.totient d *
        (Fintype.card T ^ (n ^ 2 / Nat.lcm 2 d) +
          Fintype.card T ^ ((n ^ 2 - 2 * n) / Nat.lcm 2 d) *
            tileFixedCount σ d ^ (2 * n / d)) := by
  simpa only [Nat.sub_mul, pow_two] using rectangularTorus_f_even n n σ hσ hn

end MetaMathlibExt
