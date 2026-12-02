/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Square-grid tilings fixed by a quarter-turn for even side length

On the square grid of positive even side length `n`, the four rotations of the lower-left
quadrant partition the grid. A quarter-turn invariant tiling with a design permutation `σ`
satisfying `σ ^ 4 = 1` is determined by the choice of one design in each of the `(n / 2) ^ 2`
orbit representatives in that quadrant.

## References

* Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24, Equation (11), pp. 15–16.
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.html>
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Cell map of the quarter-turn r.** For a natural number $n$, the quarter-turn $r$ acts on the
pairs $(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (for $n \ge 1$, the cells
of the $n \times n$ grid) by $(x, y) \mapsto (-1 - y, x)$, that is,
$(x, y) \mapsto (n - 1 - y, x)$ modulo $n$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Setting. -/
public def cellR (n : ℕ) (c : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (-1 - c.2, c.1)

/-- **Coordinates of a quarter-turn.** The column becomes `-1 - y` and the row becomes `x`. -/
public theorem cellR_apply (n : ℕ) (x y : ZMod n) : cellR n (x, y) = (-1 - y, x) := rfl

end

open Function

-- Reversing the coordinate switches which half contains its least representative.
private theorem complement_val (n : ℕ) [NeZero n] (x : ZMod n) :
    (-1 - x).val = n - 1 - x.val := by
  have hx := ZMod.val_lt x
  have hn : 0 < n := NeZero.pos n
  have h1 : 1 ≤ n := by omega
  have h2 : x.val ≤ n - 1 := by omega
  have hcast : ((n - 1 - x.val : ℕ) : ZMod n) = -1 - x := by
    rw [Nat.cast_sub h2, Nat.cast_sub h1, ZMod.natCast_self, ZMod.natCast_zmod_val]
    simp
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

private def quadrantCell (k : ℕ) (p : (Fin k × Fin k) × Fin 4) :
    ZMod (2 * k) × ZMod (2 * k) :=
  let x : ZMod (2 * k) := (p.1.1.val : ℕ)
  let y : ZMod (2 * k) := (p.1.2.val : ℕ)
  if p.2 = 0 then (x, y)
  else if p.2 = 1 then (-1 - y, x)
  else if p.2 = 2 then (-1 - x, -1 - y)
  else (y, -1 - x)

private def quadrantIndex (k : ℕ) (c : ZMod (2 * k) × ZMod (2 * k)) : Fin 4 :=
  if c.1.val < k then (if c.2.val < k then 0 else 3) else (if c.2.val < k then 1 else 2)

private theorem quadrantCell_step (k : ℕ) (p : Fin k × Fin k) (i : Fin 4) :
    cellR (2 * k) (quadrantCell k (p, i)) = quadrantCell k (p, i + 1) := by
  fin_cases i <;> simp [quadrantCell, cellR_apply, sub_sub_cancel]

private theorem quadrantCell_bijective (k : ℕ) [NeZero (2 * k)] :
    Bijective (quadrantCell k) := by
  have hval (a : Fin k) : ((a.val : ℕ) : ZMod (2 * k)).val = a.val :=
    ZMod.val_natCast_of_lt (by have := a.isLt; omega)
  have hlo (a : Fin k) : a.val % (2 * k) < k := by
    rw [Nat.mod_eq_of_lt (by have := a.isLt; omega)]
    exact a.isLt
  have hhi (a : Fin k) : ¬ (-1 - (a.val : ZMod (2 * k))).val < k := by
    rw [complement_val, hval]
    have := a.isLt
    omega
  have hidx (p : Fin k × Fin k) (i : Fin 4) : quadrantIndex k (quadrantCell k (p, i)) = i := by
    fin_cases i <;> simp [quadrantIndex, quadrantCell, hlo, hhi]
  have hcastInj : Injective (fun a : Fin k => (a.val : ZMod (2 * k))) := by
    intro a b hab
    apply Fin.ext
    simpa only [hval] using congrArg ZMod.val hab
  constructor
  · rintro ⟨⟨x, y⟩, i⟩ ⟨⟨u, v⟩, j⟩ h
    have hij : i = j := by simpa only [hidx] using congrArg (quadrantIndex k) h
    subst j
    refine Prod.ext ?_ (show i = i from rfl)
    apply Prod.ext <;> apply hcastInj <;> fin_cases i <;>
      simp [quadrantCell, Prod.mk.injEq] at h <;> tauto
  · rintro ⟨x, y⟩
    have hrep (z : ZMod (2 * k)) (hz : z.val < k) :
        ∃ a : Fin k, (a.val : ZMod (2 * k)) = z :=
      ⟨⟨z.val, hz⟩, ZMod.natCast_zmod_val z⟩
    have hflip (z : ZMod (2 * k)) (hz : ¬ z.val < k) : (-1 - z).val < k := by
      rw [complement_val]
      have := ZMod.val_lt z
      omega
    by_cases hx : x.val < k <;> by_cases hy : y.val < k
    · obtain ⟨a, ha⟩ := hrep x hx
      obtain ⟨b, hb⟩ := hrep y hy
      exact ⟨((a, b), 0), by simp [quadrantCell, ha, hb]⟩
    · obtain ⟨a, ha⟩ := hrep (-1 - y) (hflip y hy)
      obtain ⟨b, hb⟩ := hrep x hx
      exact ⟨((a, b), 3), by simp [quadrantCell, ha, hb, sub_sub_cancel]⟩
    · obtain ⟨a, ha⟩ := hrep y hy
      obtain ⟨b, hb⟩ := hrep (-1 - x) (hflip x hx)
      exact ⟨((a, b), 1), by simp [quadrantCell, ha, hb, sub_sub_cancel]⟩
    · obtain ⟨a, ha⟩ := hrep (-1 - x) (hflip x hx)
      obtain ⟨b, hb⟩ := hrep (-1 - y) (hflip y hy)
      exact ⟨((a, b), 2), by simp [quadrantCell, ha, hb, sub_sub_cancel]⟩

/-- **Square-grid tilings fixed by the quarter-turn for even $n$.** Let $n$ be an even positive
integer, let $T$ be a finite set and let $\sigma$ be a permutation of $T$ with $\sigma^4 = 1$.
Let $r$ be the quarter-turn of the grid $(\mathbb{Z}/n\mathbb{Z})^2$ given by
$r(x, y) = (-1 - y, x)$. Then the number of maps $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with
$F(r(c)) = \sigma(F(c))$ for every cell $c$ is $|T|^{n^2/4}$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_r_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (heven : Even n) :
    fixedTilingCount (cellR n) σ = Fintype.card T ^ (n ^ 2 / 4) := by
  obtain ⟨k, hk⟩ := heven
  have hn : n = 2 * k := by omega
  clear hk
  subst n
  let e : ((Fin k × Fin k) × Fin 4) ≃ (ZMod (2 * k) × ZMod (2 * k)) :=
    Equiv.ofBijective (quadrantCell k) (quadrantCell_bijective k)
  have hstep (p : Fin k × Fin k) (i : Fin 4) : cellR (2 * k) (e (p, i)) = e (p, i + 1) :=
    quadrantCell_step k p i
  let paint (t : T) (i : Fin 4) := (σ ^ i.val) t
  have hpaint (t : T) (i : Fin 4) : paint t (i + 1) = σ (paint t i) := by
    fin_cases i
    · simp [paint]
    · change (σ ^ 2) t = (σ * σ ^ 1) t
      rw [← pow_succ']
    · change (σ ^ 3) t = (σ * σ ^ 2) t
      rw [← pow_succ']
    · change (σ ^ 0) t = σ ((σ ^ 3) t)
      simpa only [pow_zero, pow_succ' σ 3, Equiv.Perm.mul_apply] using
        congrArg (fun ρ : Equiv.Perm T => ρ t) hσ.symm
  change Fintype.card {F : ZMod (2 * k) × ZMod (2 * k) → T //
    ∀ c, F (cellR (2 * k) c) = σ (F c)} = _
  let ext (g : Fin k × Fin k → T) (c : ZMod (2 * k) × ZMod (2 * k)) :=
    paint (g (e.symm c).1) (e.symm c).2
  have hext (g : Fin k × Fin k → T) (p : Fin k × Fin k) (i : Fin 4) :
      ext g (e (p, i)) = paint (g p) i := by simp only [ext, e.symm_apply_apply]
  let restriction : {F : ZMod (2 * k) × ZMod (2 * k) → T //
        ∀ c, F (cellR (2 * k) c) = σ (F c)} ≃ ((Fin k × Fin k) → T) :=
    { toFun := fun F p => F.val (e (p, 0))
      invFun := fun g => ⟨ext g, by
        intro c
        obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective c
        rw [hstep, hext, hext, hpaint]⟩
      left_inv := by
        intro F
        apply Subtype.ext
        funext c
        obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective c
        change ext (fun p => F.val (e (p, 0))) (e (p, i)) = _
        rw [hext (fun q => F.val (e (q, 0))) p i]
        have hnext (j : Fin 4) : F.val (e (p, j + 1)) = σ (F.val (e (p, j))) := by
          rw [← hstep]
          exact F.property _
        fin_cases i
        · simp [paint]
        · exact (hnext 0).symm
        · change paint (F.val (e (p, 0))) (1 + 1) = F.val (e (p, 1 + 1))
          rw [hnext 1, hpaint]
          congr 1
          exact (hnext 0).symm
        · change paint (F.val (e (p, 0))) ((1 + 1) + 1) = F.val (e (p, (1 + 1) + 1))
          rw [hnext (1 + 1), hpaint, hnext 1, hpaint]
          exact congrArg (fun t => σ (σ t)) (hnext 0).symm
      right_inv := by
        intro g
        funext p
        change ext g (e (p, 0)) = g p
        rw [hext]
        simp [paint] }
  rw [Fintype.card_congr restriction, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  congr 1
  rw [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_div_cancel_left _ (by decide : 0 < 4), sq]

end MetaMathlibExt
