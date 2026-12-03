/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridReflectionTilings
import Mathlib.Tactic.Ring

/-!
# Half-turn fixed tilings of even-by-odd rectangular tori

For a positive even width, a positive odd height, and a finite type of tile designs with
an involutive design permutation, a shifted half-turn has zero or two fixed cells according
as the horizontal shift is even or odd. A fixed cell must carry a fixed design; on a pair of
exchanged cells one design can be chosen freely. Translation by one pairs the shifts of
opposite parity.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Lemma 25 (pp. 16–17) and Theorem 35,
  equation (32c) (p. 23). <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
* The cardinality argument adapts `fixedTilingCount_shiftedHalfTurn` in
  `MathlibExt.Combinatorics.Enumerative.CylinderHalfTurnEven` and the representative-count and
  distinct-root arguments in `fixedTilingCount_torusHalfTurn` and
  `card_reflection_shift_solutions_even` in
  `MathlibExt.Combinatorics.Enumerative.RectangularTorusHalfTurnEvenEven`
  (<https://github.com/facebookresearch/atlas-lean/pull/13633>).
-/

open scoped BigOperators

namespace MetaMathlibExt

private theorem card_shiftedHalfTurn_fixed_even_odd (n m : ℕ) [NeZero n] [NeZero m]
    (hn : Even n) (hm : Odd m) (a : ZMod n) (b : ZMod m) :
    Fintype.card {c : ZMod n × ZMod m // cellR2 n m (c.1 + a, c.2 + b) = c} =
      if Odd a.val then 2 else 0 := by
  let e : {c : ZMod n × ZMod m // cellR2 n m (c.1 + a, c.2 + b) = c} ≃
      ({x : ZMod n // x = -1 - x - a} × {y : ZMod m // y = -1 - y - b}) :=
    (Equiv.subtypeEquivRight fun ⟨x, y⟩ => by
      simp only [cellR2, sub_add_eq_sub_sub, Prod.mk.injEq]
      exact and_congr eq_comm eq_comm).trans Equiv.subtypeProdEquivProd
  have hy : (Finset.univ.filter fun y : ZMod m => y = -1 - y - b) =
      {(((m + 1) / 2 : ℕ) : ZMod m) * (-1 - b)} := by
    ext y
    simpa using Set.ext_iff.mp (reflection_shift_solutions_odd m b hm) y
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype, hy,
    Finset.card_singleton, mul_one]
  by_cases ha : Odd a.val
  · let u : ℤ := (-1 - a.val) / 2
    let v : ℤ := ((n : ℤ) - 1 - a.val) / 2
    have huv : v - u = ((n / 2 : ℕ) : ℤ) := by
      have hn₂ := Nat.even_iff.mp hn
      have ha₂ := Nat.odd_iff.mp ha
      dsimp [u, v]
      omega
    have hne : (u : ZMod n) ≠ (v : ZMod n) := by
      intro he
      have h : (v : ZMod n) - (u : ZMod n) = (n / 2 : ℕ) := by
        simpa only [Int.cast_sub, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod n)) huv
      rw [← he, sub_self] at h
      have hval := congrArg ZMod.val h
      have hn₀ := NeZero.ne n
      have hn₂ := Nat.even_iff.mp hn
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : n / 2 < n)] at hval
      omega
    have hx : (Finset.univ.filter fun x : ZMod n => x = -1 - x - a) =
        {(u : ZMod n), (v : ZMod n)} := by
      ext x
      simpa [u, v] using Set.ext_iff.mp (reflection_shift_solutions_even_odd n a hn ha) x
    rw [ite_eq_left ha, hx, Finset.card_pair hne]
  · have hx : (Finset.univ.filter fun x : ZMod n => x = -1 - x - a) = ∅ := by
      ext x
      simpa using Set.ext_iff.mp (reflection_shift_solutions_even_even n a hn
        (Nat.not_odd_iff_even.mp ha)) x
    rw [ite_eq_right ha, hx, Finset.card_empty]

private theorem fixedTilingCount_shiftedHalfTurn_even_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (hn : Even n) (hm : Odd m) (a : ZMod n) (b : ZMod m)
    (σ : Equiv.Perm T) (hσ : Function.Involutive σ) :
    fixedTilingCount (fun c => cellR2 n m (c.1 + a, c.2 + b)) σ =
      if Odd a.val then Fintype.card T ^ (n * m / 2 - 1) * tileFixedCount σ 1 ^ 2
      else Fintype.card T ^ (n * m / 2) := by
  classical
  let α := ZMod n × ZMod m
  let φ (c : α) := cellR2 n m (c.1 + a, c.2 + b)
  have hφ : Function.Involutive φ := fun c => Prod.ext
    (by dsimp [φ, cellR2]; ring) (by dsimp [φ, cellR2]; ring)
  let label := Fintype.equivFin α
  let p (c : α) : Prop := label c < label (φ c)
  let q (c : α) : Prop := label (φ c) < label c
  have hfixed (c) (h : φ c = c) : ¬p c := by simp [p, h]
  have hflip (c) (h : φ c ≠ c) : p (φ c) ↔ ¬p c := by
    simp only [p, hφ c, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left fun he => h (label.injective he))
  -- The half-turn pairs the two halves of the nonfixed cells.
  have hq : Fintype.card (Subtype q) = Fintype.card (Subtype p) :=
    Fintype.card_congr ((hφ.toPerm φ).subtypeEquiv fun c => by
      change label (φ c) < label c ↔ label (φ c) < label (φ (φ c))
      rw [hφ c])
  have hpq : Disjoint p q := fun _ hp hq c hc => (lt_asymm (hp c hc) (hq c hc)).elim
  let e : {c // φ c ≠ c} ≃ {c // p c ∨ q c} := Equiv.subtypeEquivRight fun c => by
    dsimp [p, q]
    rw [or_comm, ← ne_iff_lt_or_gt]
    exact not_congr label.injective.eq_iff.symm
  have hcard := Fintype.card_subtype_compl (fun c => φ c = c)
  rw [Fintype.card_congr e, Fintype.card_subtype_or_disjoint p q hpq, hq] at hcard
  have hα : Fintype.card α = n * m := by simp [α, Fintype.card_prod, ZMod.card]
  have hreps : Fintype.card (Subtype p) = (n * m - Fintype.card {c // φ c = c}) / 2 := by
    calc
      Fintype.card (Subtype p) = (Fintype.card α - Fintype.card {c // φ c = c}) / 2 := by
        rw [← hcard, ← two_mul]
        simp
      _ = _ := congrArg (fun k => (k - Fintype.card {c // φ c = c}) / 2) hα
  have htile : Fintype.card {d : T // σ d = d} = tileFixedCount σ 1 := by
    rw [tileFixedCount]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun d => by rw [pow_one])
  have hcell : Fintype.card {c // φ c = c} = if Odd a.val then 2 else 0 :=
    card_shiftedHalfTurn_fixed_even_odd n m hn hm a b
  change fixedTilingCount φ σ = _
  rw [fixedTilingCount, Fintype.card_congr (fixedTilingsEquiv φ hφ p hfixed hflip σ hσ),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hreps, htile, hcell]
  by_cases ha : Odd a.val
  · simp only [ite_eq_left ha, show (n * m - 2) / 2 = n * m / 2 - 1 by omega]
  · simp only [ite_eq_right ha, Nat.sub_zero, pow_zero, mul_one]

/-- **Half-turn fixed points on the rectangular torus, $n$ even and $m$ odd.** Let $T$ be a
finite set of tile designs, $\sigma$ a permutation of $T$ with $\sigma^2 = 1$, $n$ a positive
even integer and $m$ a positive odd integer. For a shift
$(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$, count the maps
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(-1-x-a, -1-y-b) = \sigma(F(x, y))$ for all
cells $(x, y)$, and let $\mathrm{fxpt}$ be the sum of these counts over all $nm$ shifts (the
torus fixed-point count of the half-turn $r^2$). Write $t_{\mathrm{id}} = |T|$ and let
$t_{r^2}$ be the number of designs $d \in T$ with $\sigma(d) = d$. Then
$$2\,\mathrm{fxpt} = nm\left(t_{\mathrm{id}}^{nm/2} + t_{\mathrm{id}}^{nm/2-1}\,t_{r^2}^2\right).$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 35. -/
public theorem rectangularTorus_r2_even_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hn : Even n) (hm : Odd m) :
    2 * torusShiftSum n m (cellR2 n m) σ =
      n * m * (Fintype.card T ^ (n * m / 2) +
        Fintype.card T ^ (n * m / 2 - 1) * tileFixedCount σ 1 ^ 2) := by
  have htiles : Function.Involutive σ := fun t => by simpa [sq] using DFunLike.congr_fun hσ t
  let A := Fintype.card T ^ (n * m / 2)
  let B := Fintype.card T ^ (n * m / 2 - 1) * tileFixedCount σ 1 ^ 2
  let f (a : ZMod n) := if Odd a.val then B else A
  have hflip (a : ZMod n) : Odd (a + 1).val ↔ ¬Odd a.val := by
    have hn₂ := Nat.even_iff.mp hn
    have hn₁ : n ≠ 1 := by omega
    simp only [Nat.odd_iff, ZMod.val_add, ZMod.val_one'' hn₁,
      Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp hn)]
    omega
  rw [torusShiftSum]
  simp_rw [fixedTilingCount_shiftedHalfTurn_even_odd n m hn hm _ _ σ htiles]
  change 2 * (∑ a : ZMod n, ∑ _b : ZMod m, f a) = n * m * (A + B)
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, Nat.nsmul_eq_mul]
  have hsum : (∑ a : ZMod n, m * f (a + 1)) = ∑ a : ZMod n, m * f a :=
    Equiv.sum_comp (Equiv.addRight 1) (fun a => m * f a)
  calc
    2 * (∑ a : ZMod n, m * f a) = (∑ a : ZMod n, m * f (a + 1)) + ∑ a : ZMod n, m * f a := by
      rw [hsum, two_mul]
    _ = ∑ a : ZMod n, m * (A + B) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_add]
      by_cases ha : Odd a.val <;> simp [f, hflip, ha, add_comm]
    _ = n * m * (A + B) := by simp [ZMod.card, Nat.mul_assoc]

end MetaMathlibExt
