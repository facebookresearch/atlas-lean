/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridReflectionTilings
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Half-turn fixed tilings of even-by-even rectangular tori

For positive even side lengths and a finite set of tile designs with an involutive design
permutation, the shifted half-turn has four fixed cells if both shifts are odd, and none
otherwise. One tile on each two-cell orbit determines the tile on its partner; a fixed cell
must carry a fixed tile. Exactly one quarter of shifts have two odd coordinates.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Lemma 25 (pp. 16–17) and Theorem 35,
  equation (32a) (p. 23). <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
* The representative count extends the cardinality argument of `fixedTilingCount_shiftedHalfTurn`
  in `MathlibExt.Combinatorics.Enumerative.CylinderHalfTurnEven` to allow fixed cells. Choosing the
  smaller of two finite labels as representative also appears in `rectangularGrid_r2_even`
  (https://github.com/facebookresearch/atlas-lean/pull/12970).
-/

open scoped BigOperators

namespace MetaMathlibExt

/-- **Fixed residues of an even shifted reflection.** For positive even `n`, the reflection
`x ↦ -1 - x - a` of `ZMod n` fixes two residues if `a.val` is odd, and none otherwise. -/
public theorem card_reflection_shift_solutions_even (n : ℕ) [NeZero n] (hn : Even n) (a : ZMod n) :
    Fintype.card {x : ZMod n // x = -1 - x - a} = if Odd a.val then 2 else 0 := by
  rw [Fintype.card_subtype]
  by_cases ha : Odd a.val
  · let u : ℤ := (-1 - a.val) / 2
    let v : ℤ := ((n : ℤ) - 1 - a.val) / 2
    have huv : v - u = ((n / 2 : ℕ) : ℤ) := by
      obtain ⟨k, hk⟩ := hn
      obtain ⟨j, hj⟩ := ha
      dsimp [u, v]
      generalize a.val = av at hj ⊢
      rw [hk, hj]
      push_cast
      omega
    have hne : (u : ZMod n) ≠ (v : ZMod n) := by
      intro he
      have h : (v : ZMod n) - (u : ZMod n) = (n / 2 : ℕ) := by
        simpa only [Int.cast_sub, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod n)) huv
      rw [← he, sub_self] at h
      have hval := congrArg ZMod.val h
      have hn₀ := NeZero.ne n
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : n / 2 < n)] at hval
      have := Nat.even_iff.mp hn
      omega
    have hs : (Finset.univ.filter fun x : ZMod n => x = -1 - x - a) =
        {(u : ZMod n), (v : ZMod n)} := by
      ext x
      simpa [u, v] using Set.ext_iff.mp (reflection_shift_solutions_even_odd n a hn ha) x
    rw [ite_eq_left ha, hs, Finset.card_pair hne]
  · have hs : (Finset.univ.filter fun x : ZMod n => x = -1 - x - a) = ∅ := by
      ext x
      simpa using Set.ext_iff.mp (reflection_shift_solutions_even_even n a hn
        (Nat.not_odd_iff_even.mp ha)) x
    rw [ite_eq_right ha, hs, Finset.card_empty]

end MetaMathlibExt

namespace ZMod

/-- **Odd representatives modulo an even modulus.** For positive even `n`, exactly `n / 2`
residues in `ZMod n` have odd canonical representatives. -/
public theorem card_filter_odd_val (n : ℕ) [NeZero n] (hn : Even n) :
    (Finset.univ.filter fun a : ZMod n => Odd a.val).card = n / 2 := by
  have hmod := Nat.even_iff.mp hn
  have hval (i : Fin (n / 2)) : ((2 * i.val + 1 : ℕ) : ZMod n).val = 2 * i.val + 1 :=
    ZMod.val_natCast_of_lt (by have := i.isLt; omega)
  let e : Fin (n / 2) ≃ {a : ZMod n // Odd a.val} :=
    { toFun := fun i => ⟨(2 * i.val + 1 : ℕ), by rw [hval]; exact ⟨i.val, rfl⟩⟩
      invFun := fun a => ⟨a.val.val / 2, by have := ZMod.val_lt a.val; omega⟩
      left_inv := fun i => Fin.ext (by simp only [hval]; omega)
      right_inv := fun a => Subtype.ext (by
        have ha := Nat.odd_iff.mp a.property
        change ((2 * (a.val.val / 2) + 1 : ℕ) : ZMod n) = a.val
        rw [show 2 * (a.val.val / 2) + 1 = a.val.val by omega, ZMod.natCast_zmod_val]) }
  simpa only [Fintype.card_fin, Fintype.card_subtype] using (Fintype.card_congr e).symm

end ZMod

namespace MetaMathlibExt

private theorem fixedTilingCount_torusHalfTurn {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (hn : Even n) (hm : Even m) (a : ZMod n) (b : ZMod m)
    (σ : Equiv.Perm T) (hσ : Function.Involutive σ) :
    fixedTilingCount (fun c => cellR2 n m (c.1 + a, c.2 + b)) σ =
      if Odd a.val ∧ Odd b.val then
        Fintype.card T ^ (n * m / 2 - 2) * tileFixedCount σ 1 ^ 4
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
    have hne : label (φ c) ≠ label c := fun he => h (label.injective he)
    simp only [p, hφ c, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left hne)
  -- The nonfixed cells split into the smaller and larger representatives of each pair.
  have hq : Fintype.card (Subtype q) = Fintype.card (Subtype p) :=
    Fintype.card_congr ((hφ.toPerm φ).subtypeEquiv fun c => by
      change label (φ c) < label c ↔ label (φ c) < label (φ (φ c))
      rw [hφ c])
  have hreps : Fintype.card (Subtype p) = (n * m - Fintype.card {c // φ c = c}) / 2 := by
    have hdisj : Disjoint p q := fun _ hp hq c hc => (lt_asymm (hp c hc) (hq c hc)).elim
    have he : {c // φ c ≠ c} ≃ {c // p c ∨ q c} := Equiv.subtypeEquivRight fun c => by
      dsimp [p, q]
      rw [← ne_iff_lt_or_gt]
      exact ⟨fun h he => h (label.injective he.symm), fun h he => h (congrArg label he.symm)⟩
    have hα : Fintype.card α = n * m := by simp [α, Fintype.card_prod, ZMod.card]
    have hcard := Fintype.card_subtype_compl (fun c => φ c = c)
    rw [Fintype.card_congr he, Fintype.card_subtype_or_disjoint p q hdisj, hq] at hcard
    calc
      Fintype.card (Subtype p) =
          (Fintype.card (Subtype p) + Fintype.card (Subtype p)) / 2 := by omega
      _ = (Fintype.card α - Fintype.card {c // φ c = c}) / 2 := congrArg (· / 2) hcard
      _ = _ := congrArg (fun k => (k - Fintype.card {c // φ c = c}) / 2) hα
  have hcell : Fintype.card {c // φ c = c} = if Odd a.val ∧ Odd b.val then 4 else 0 := by
    let e : {c // φ c = c} ≃
        ({x : ZMod n // x = -1 - x - a} × {y : ZMod m // y = -1 - y - b}) :=
      (Equiv.subtypeEquivRight fun ⟨x, y⟩ => by
        simp only [φ, cellR2, sub_add_eq_sub_sub, Prod.mk.injEq]
        exact and_congr eq_comm eq_comm).trans Equiv.subtypeProdEquivProd
    rw [Fintype.card_congr e, Fintype.card_prod, card_reflection_shift_solutions_even n hn,
      card_reflection_shift_solutions_even m hm]
    by_cases ha : Odd a.val <;> by_cases hb : Odd b.val <;> simp [ha, hb]
  have htile : Fintype.card {d : T // σ d = d} = tileFixedCount σ 1 := by
    rw [tileFixedCount]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by rw [pow_one])
  change fixedTilingCount φ σ = _
  rw [fixedTilingCount, Fintype.card_congr (fixedTilingsEquiv φ hφ p hfixed hflip σ hσ),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hreps, htile, hcell]
  by_cases h : Odd a.val ∧ Odd b.val
  · simp only [ite_eq_left h, show (n * m - 4) / 2 = n * m / 2 - 2 by omega]
  · simp only [ite_eq_right h, Nat.sub_zero, pow_zero, mul_one]

/-- **Half-turn fixed points on the rectangular torus, both sides even.** Let $T$ be a finite
set of tile designs, $\sigma$ a permutation of $T$ with $\sigma^2 = 1$, and $n, m$ positive even
integers. For a shift $(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$, count the maps
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(-1-x-a, -1-y-b) = \sigma(F(x, y))$ for all
cells $(x, y)$, and let $\mathrm{fxpt}$ be the sum of these counts over all $nm$ shifts (the
torus fixed-point count of the half-turn $r^2$). Write $t_{\mathrm{id}} = |T|$ and let
$t_{r^2}$ be the number of designs $d \in T$ with $\sigma(d) = d$. Then
$$4\,\mathrm{fxpt} =
nm\left(3\,t_{\mathrm{id}}^{nm/2} + t_{\mathrm{id}}^{nm/2-2}\,t_{r^2}^4\right).$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 35. -/
public theorem rectangularTorus_r2_even_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hn : Even n) (hm : Even m) :
    4 * torusShiftSum n m (cellR2 n m) σ =
      n * m * (3 * Fintype.card T ^ (n * m / 2) +
        Fintype.card T ^ (n * m / 2 - 2) * tileFixedCount σ 1 ^ 4) := by
  have htiles : Function.Involutive σ := fun t => by simpa [sq] using DFunLike.congr_fun hσ t
  let p (ab : ZMod n × ZMod m) : Prop := Odd ab.1.val ∧ Odd ab.2.val
  let s : Finset (ZMod n × ZMod m) := Finset.univ
  have hs : s.card = n * m := by simp [s, Fintype.card_prod, ZMod.card]
  have hp : (s.filter p).card = (n / 2) * (m / 2) := by
    have hprod : s.filter p = (Finset.univ.filter fun a : ZMod n => Odd a.val) ×ˢ
        (Finset.univ.filter fun b : ZMod m => Odd b.val) := by
      ext ab
      simp [s, p]
    rw [hprod, Finset.card_product, ZMod.card_filter_odd_val n hn, ZMod.card_filter_odd_val m hm]
  have hfour : 4 * ((n / 2) * (m / 2)) = n * m := calc
    _ = (2 * (n / 2)) * (2 * (m / 2)) := by ring
    _ = n * m := by
      rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp hn),
        Nat.mul_div_cancel' (even_iff_two_dvd.mp hm)]
  have hnotp : (s.filter fun ab => ¬p ab).card = 3 * ((n / 2) * (m / 2)) := by
    have := Finset.card_filter_add_card_filter_not (s := s) (p := p)
    omega
  rw [torusShiftSum, ← Finset.sum_product', Finset.univ_product_univ]
  simp_rw [fixedTilingCount_torusHalfTurn n m hn hm _ _ σ htiles]
  change 4 * (∑ ab ∈ s, if p ab then _ else _) = _
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, hp,
    hnotp, ← hfour]
  ring

end MetaMathlibExt
