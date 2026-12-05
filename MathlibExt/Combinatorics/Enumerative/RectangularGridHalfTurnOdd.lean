/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridReflectionTilings
import Mathlib.Data.Fintype.Sum

/-!
# Half-turn fixed tilings of odd-area rectangular grids

On a positive `n × m` grid of odd area, the half-turn has one fixed cell and pairs all other
cells. For a finite type of tile designs with decidable equality and a design permutation whose
square is the identity, a fixed tiling is specified by one arbitrary design per pair and a
permutation-fixed design at the centre. The proof needs only this one design permutation, not an
action of the whole rectangle group.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 22, equation (3) (pp. 13–14).
  The restriction to orbit representatives uses Theorem 20 (p. 12); the fixed-coordinate
  calculation uses Lemma 25 at zero shift (p. 16).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
* As in `squareGrid_r2_odd` in `MathlibExt.Combinatorics.Enumerative.SquareGridR2Odd`, the proof
  applies `fixedTilingsEquiv` after counting singleton orbits and two-cell orbits.
-/

namespace MetaMathlibExt

/-- **Rectangular-grid tilings fixed by the half-turn, $nm$ odd.** Let $n$ and $m$ be positive
integers with $nm$ odd, let $T$ be a finite set of tiles, let $\sigma$ be a permutation of $T$ with
$\sigma^2 = 1$, and let $t$ be the number of tiles $d \in T$ with $\sigma(d) = d$. Let $r^2$ be
the half-turn of $\mathbb{Z}/n \times \mathbb{Z}/m$ given by $r^2(x, y) = (-1 - x, -1 - y)$. Then
the number of tilings $F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with
$F(r^2(c)) = \sigma(F(c))$ for every cell $c$ equals $|T|^{(nm-1)/2} \, t$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 22. -/
public theorem rectangularGrid_r2_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hodd : Odd (n * m)) :
    fixedTilingCount (cellR2 n m) σ =
      Fintype.card T ^ ((n * m - 1) / 2) * tileFixedCount σ 1 := by
  classical
  let φ := cellR2 n m
  have hφ : Function.Involutive φ := fun c => by simp [φ, cellR2]
  obtain ⟨hn, hm⟩ := Nat.odd_mul.mp hodd
  -- Each coordinate has exactly one fixed value, by the odd reflection equation at shift zero.
  have coord (k : ℕ) [NeZero k] (hk : Odd k) (x : ZMod k) :
      -1 - x = x ↔ x = (((k + 1) / 2 : ℕ) : ZMod k) * (-1) := by
    rw [show (-1 - x = x) ↔ x = -1 - x from eq_comm]
    simpa only [Set.mem_ofPred_eq, Set.mem_singleton_iff, sub_zero] using
      Set.ext_iff.mp (reflection_shift_solutions_odd k 0 hk) x
  let center : ZMod n × ZMod m :=
    (↑((n + 1) / 2 : ℕ) * (-1), ↑((m + 1) / 2 : ℕ) * (-1))
  have hcenter (c : ZMod n × ZMod m) : φ c = c ↔ c = center := by
    obtain ⟨x, y⟩ := c
    simp only [φ, cellR2, center, Prod.mk.injEq, coord n hn, coord m hm]
  have hfixedCard : Fintype.card {c // φ c = c} = 1 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hcenter), Fintype.card_subtype_eq]
  -- Label the cells and choose the lower label from each two-cycle.
  let label := Fintype.equivFin (ZMod n × ZMod m)
  let p (c : ZMod n × ZMod m) := label c < label (φ c)
  let q (c : ZMod n × ZMod m) := label (φ c) < label c
  have hfixed (c) (hc : φ c = c) : ¬ p c := by simp [p, hc]
  have hflip (c) (hc : φ c ≠ c) : p (φ c) ↔ ¬ p c := by
    change label (φ c) < label (φ (φ c)) ↔ ¬ label c < label (φ c)
    rw [hφ, not_lt, lt_iff_le_and_ne]
    simp [show label (φ c) ≠ label c from fun h => hc (label.injective h)]
  have hpaired : Fintype.card (Subtype p) = Fintype.card (Subtype q) :=
    Fintype.card_congr ((hφ.toPerm φ).subtypeEquiv fun c => by
      change label c < label (φ c) ↔ label (φ (φ c)) < label (φ c)
      rw [hφ c])
  have hdisjoint : Disjoint p q :=
    fun _ hp hq c hc => (not_lt_of_gt (hp c hc)) (hq c hc)
  have hmoving (c) : (¬ φ c = c) ↔ p c ∨ q c := by
    change (φ c ≠ c) ↔ label c < label (φ c) ∨ label (φ c) < label c
    rw [← ne_iff_lt_or_gt, label.injective.ne_iff, ne_comm]
  -- The moved cells split into equal-size sets of representatives and their partners.
  have hcount : n * m - 1 = Fintype.card (Subtype p) + Fintype.card (Subtype p) := calc
    _ = Fintype.card {c // ¬ φ c = c} := by
      rw [Fintype.card_subtype_compl (fun c => φ c = c), Fintype.card_prod, ZMod.card,
        ZMod.card, hfixedCard]
    _ = Fintype.card {c // p c ∨ q c} := Fintype.card_congr (Equiv.subtypeEquivRight hmoving)
    _ = _ := by rw [Fintype.card_subtype_or_disjoint p q hdisjoint, ← hpaired]
  have hreps : Fintype.card (Subtype p) = (n * m - 1) / 2 := by rw [hcount]; omega
  have htiles : Function.Involutive σ := fun t => by
    simpa [sq] using DFunLike.congr_fun hσ t
  rw [fixedTilingCount, Fintype.card_congr (fixedTilingsEquiv φ hφ p hfixed hflip σ htiles),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hreps, hfixedCard, pow_one]
  simp only [tileFixedCount, pow_one]

end MetaMathlibExt
