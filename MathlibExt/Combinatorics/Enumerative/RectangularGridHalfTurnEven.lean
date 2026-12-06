/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings

/-!
# Half-turn fixed tilings of even-area rectangular grids

On a positive `n × m` grid with even area, the half-turn pairs every cell with a distinct
partner. For a finite set of tiles and a design permutation whose square is the identity,
choosing a tile on one cell from each pair determines a fixed tiling. No action of the whole
rectangle group is needed.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 20 (p. 12), Theorem 22,
  equation (3) (pp. 13–14), and Lemma 25 (pp. 16–17).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
* The proof uses `fixedTilingsEquiv` and `reflection_shift_solutions_even_even` from
  `MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings`. Its counting argument, which
  bijects representatives with their complement before applying `fixedTilingsEquiv`, is adapted
  from the private `fixedTilingCount_shiftedHalfTurn` in
  `MathlibExt.Combinatorics.Enumerative.CylinderHalfTurnEven`.
-/

namespace MetaMathlibExt

/-- **Rectangular-grid tilings fixed by the half-turn, $nm$ even.** Let $n$ and $m$ be positive
integers with $nm$ even, let $T$ be a finite set of tiles and let $\sigma$ be a permutation of $T$
with $\sigma^2 = 1$. Let $r^2$ be the half-turn of $\mathbb{Z}/n \times \mathbb{Z}/m$ given by
$r^2(x, y) = (-1 - x, -1 - y)$. Then the number of tilings
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(r^2(c)) = \sigma(F(c))$ for every cell $c$
equals $|T|^{nm/2}$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 22. -/
public theorem rectangularGrid_r2_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (heven : Even (n * m)) :
    fixedTilingCount (cellR2 n m) σ = Fintype.card T ^ (n * m / 2) := by
  classical
  let φ := cellR2 n m
  have hφ : Function.Involutive φ := fun c => by simp [φ, cellR2]
  have noFixedCoord {k : ℕ} [NeZero k] (hk : Even k) (x : ZMod k) : x ≠ -1 - x := by
    have h := reflection_shift_solutions_even_even k 0 hk (by simp)
    intro hx
    have hx' : x ∈ {y : ZMod k | y = -1 - y - 0} := by simpa using hx
    rw [h] at hx'
    exact hx'
  have free (c : ZMod n × ZMod m) : φ c ≠ c := by
    intro h
    rcases Nat.even_mul.mp heven with hn | hm
    · exact noFixedCoord hn c.1 (congrArg Prod.fst h).symm
    · exact noFixedCoord hm c.2 (congrArg Prod.snd h).symm
  let _ : IsEmpty {c // φ c = c} := ⟨fun c => free c.1 c.2⟩
  -- In each pair, choose the cell with the smaller label in a finite enumeration.
  let label := Fintype.equivFin (ZMod n × ZMod m)
  let p (c : ZMod n × ZMod m) : Prop := label c < label (φ c)
  have flip (c) : p (φ c) ↔ ¬p c := by
    change label (φ c) < label (φ (φ c)) ↔ ¬label c < label (φ c)
    rw [hφ c]
    rcases lt_or_gt_of_ne (fun h => free c (label.injective h.symm) :
        label c ≠ label (φ c)) with h | h
    · simp [h, not_lt_of_gt h]
    · simp [h, not_lt_of_gt h]
  have hcard : n * m - Fintype.card (Subtype p) = Fintype.card (Subtype p) := by
    simpa only [Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card] using
      Fintype.card_congr ((hφ.toPerm φ).subtypeEquiv fun c => (flip c).symm)
  have hreps : Fintype.card (Subtype p) = n * m / 2 := by omega
  have htiles : Function.Involutive σ := fun t => by
    simpa [sq] using DFunLike.congr_fun hσ t
  rw [fixedTilingCount, Fintype.card_congr (fixedTilingsEquiv φ hφ p
    (fun c h => (free c h).elim) (fun c _ => flip c) σ htiles)]
  simp [hreps]

end MetaMathlibExt
