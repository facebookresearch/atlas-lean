/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tilings fixed by the inverse quarter-turn of an even square grid

For an even positive side length `n` and a permutation `σ` of a finite set `T` of designs
with `σ ^ 4 = 1`, the inverse quarter-turn fixes `|T| ^ (n ^ 2 / 4)` tilings.
Every orbit meets the lower-left quadrant exactly once. A choice of design there extends
uniquely by applying `σ` along the four successive cells of the orbit.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24, equation (11) (pp. 15–16).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Cell map of the three-quarter turn r³.** For a natural number $n$, the three-quarter turn
$r^3$ acts on the pairs $(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (for
$n \ge 1$, the cells of the $n \times n$ grid) by $(x, y) \mapsto (y, -1 - x)$, that is,
$(x, y) \mapsto (y, n - 1 - x)$ modulo $n$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Setting. -/
public def cellR3 (n : ℕ) (c : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (c.2, -1 - c.1)

/-- **Coordinates of the inverse quarter-turn.** The first coordinate is the old second
coordinate, and the second is the reflection of the old first coordinate modulo `n`. -/
public theorem cellR3_apply (n : ℕ) (c : ZMod n × ZMod n) :
    cellR3 n c = (c.2, -1 - c.1) := rfl

private theorem val_complement {n : ℕ} [NeZero n] (x : ZMod n) :
    (-1 - x).val = n - 1 - x.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [ZMod.val_sub, ZMod.val_neg_one, Nat.succ_sub_one]
    rw [ZMod.val_neg_one]
    exact Nat.le_of_lt_succ x.val_lt

-- Starting in the lower-left quadrant, label the four successive positions of each orbit.
private def orbitCell (n k : ℕ) (i : Fin 4) (q : Fin k × Fin k) : ZMod n × ZMod n :=
  let x : ZMod n := q.1.val
  let y : ZMod n := q.2.val
  ![(x, y), (y, -1 - x), (-1 - x, -1 - y), (-1 - y, x)] i

private theorem orbitCell_next (n k : ℕ) (i : Fin 4) (q : Fin k × Fin k) :
    cellR3 n (orbitCell n k i q) = orbitCell n k (i + 1) q := by
  fin_cases i <;> simp [orbitCell, cellR3_apply]

private theorem orbitCell_coordinates {n k : ℕ} [NeZero n] (hn : n = k + k)
    (q : Fin k × Fin k) (i : Fin 4) :
    ((orbitCell n k i q).1.val, (orbitCell n k i q).2.val) =
      ![(q.1.val, q.2.val), (q.2.val, n - 1 - q.1.val),
        (n - 1 - q.1.val, n - 1 - q.2.val), (n - 1 - q.2.val, q.1.val)] i := by
  have h₁ : q.1.val < n := by have := q.1.isLt; omega
  have h₂ : q.2.val < n := by have := q.2.isLt; omega
  fin_cases i <;> simp [orbitCell, val_complement, ZMod.val_natCast, Nat.mod_eq_of_lt h₁,
    Nat.mod_eq_of_lt h₂]

private theorem orbitCell_bijective {n k : ℕ} [NeZero n] (hn : n = k + k) :
    Function.Bijective (fun p : Fin 4 × (Fin k × Fin k) => orbitCell n k p.1 p.2) := by
  constructor
  · rintro ⟨i, x, y⟩ ⟨j, u, v⟩ he
    have H := congrArg (fun c : ZMod n × ZMod n => (c.1.val, c.2.val)) he
    dsimp only at H
    rw [orbitCell_coordinates hn, orbitCell_coordinates hn] at H
    have hx := x.isLt
    have hy := y.isLt
    have hu := u.isLt
    have hv := v.isLt
    fin_cases i <;> fin_cases j <;> simp [Prod.mk.injEq, Fin.ext_iff] at H ⊢ <;> omega
  · rintro ⟨x, y⟩
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    have flipx : n - 1 - x.val < k ↔ k ≤ x.val := by omega
    have flipy : n - 1 - y.val < k ↔ k ≤ y.val := by omega
    have finish (i : Fin 4) (q : Fin k × Fin k)
        (h : ![(q.1.val, q.2.val), (q.2.val, n - 1 - q.1.val),
          (n - 1 - q.1.val, n - 1 - q.2.val), (n - 1 - q.2.val, q.1.val)] i =
            (x.val, y.val)) : orbitCell n k i q = (x, y) := by
      have h' := (orbitCell_coordinates hn q i).trans h
      exact Prod.ext (ZMod.val_injective _ (congrArg Prod.fst h'))
        (ZMod.val_injective _ (congrArg Prod.snd h'))
    by_cases h₁ : x.val < k <;> by_cases h₂ : y.val < k
    · exact ⟨(0, ⟨x.val, h₁⟩, ⟨y.val, h₂⟩), finish 0 _ rfl⟩
    · refine ⟨(1, ⟨n - 1 - y.val, flipy.mpr (by omega)⟩, ⟨x.val, h₁⟩), finish 1 _ ?_⟩
      exact Prod.ext rfl (show n - 1 - (n - 1 - y.val) = y.val by omega)
    · refine ⟨(3, ⟨y.val, h₂⟩, ⟨n - 1 - x.val, flipx.mpr (by omega)⟩), finish 3 _ ?_⟩
      exact Prod.ext (show n - 1 - (n - 1 - x.val) = x.val by omega) rfl
    · refine ⟨(2, ⟨n - 1 - x.val, flipx.mpr (by omega)⟩,
        ⟨n - 1 - y.val, flipy.mpr (by omega)⟩), finish 2 _ ?_⟩
      exact Prod.ext (show n - 1 - (n - 1 - x.val) = x.val by omega)
        (show n - 1 - (n - 1 - y.val) = y.val by omega)

-- A tiling on a four-cycle is determined by its phase-zero value.
private def fixedTilingsEquivFour {α β T : Type*} (φ : α → α) (σ : Equiv.Perm T)
    (hσ : σ ^ 4 = 1) (e : Fin 4 × β ≃ α)
    (he : ∀ i q, φ (e (i, q)) = e (i + 1, q)) :
    {F : α → T // ∀ c, F (φ c) = σ (F c)} ≃ (β → T) := by
  let extend (f : β → T) (c : α) : T := (σ ^ (e.symm c).1.val) (f (e.symm c).2)
  have hext (f : β → T) (i : Fin 4) (q : β) :
      extend f (e (i, q)) = (σ ^ i.val) (f q) := by simp [extend]
  refine
    { toFun := fun F q => F.1 (e (0, q))
      invFun := fun f => ⟨extend f, ?_⟩
      left_inv := ?_
      right_inv := fun f => funext fun q => by simp [hext] }
  · intro c
    obtain ⟨⟨i, q⟩, rfl⟩ := e.surjective c
    rw [he, hext, hext]
    have step₄ (t : T) : σ (σ (σ (σ t))) = t := by
      calc
        _ = (σ ^ 4) t := by simp [pow_succ']
        _ = t := by simp [hσ]
    fin_cases i <;> simp [pow_succ', step₄]
  · intro F
    apply Subtype.ext
    funext c
    obtain ⟨⟨i, q⟩, rfl⟩ := e.surjective c
    refine (hext (fun q => F.1 (e (0, q))) i q).trans ?_
    have hstep (j : Fin 4) := (he j q) ▸ F.2 (e (j, q))
    have h₀ : F.1 (e ((1 : Fin 4), q)) = σ (F.1 (e (0, q))) := hstep 0
    have h₁ : F.1 (e ((2 : Fin 4), q)) = σ (F.1 (e (1, q))) := hstep 1
    have h₂ : F.1 (e ((3 : Fin 4), q)) = σ (F.1 (e (2, q))) := hstep 2
    fin_cases i <;> simp [pow_succ', h₀, h₁, h₂]

/-- **Square-grid tilings fixed by the rotation $r^3$, even $n$.** Let $n$ be an even positive
integer, let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^4 = 1$. Let $r^3$ be the cell map $(x, y) \mapsto (y, -1-x)$ of the $n \times n$ grid
$(\mathbb{Z}/n\mathbb{Z})^2$. Then the number of tilings $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$
with $F(r^3(c)) = \sigma(F(c))$ for every cell $c$ equals $|T|^{n^2/4}$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_r3_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (heven : Even n) :
    fixedTilingCount (cellR3 n) σ = Fintype.card T ^ (n ^ 2 / 4) := by
  obtain ⟨k, hk⟩ := heven
  let e : Fin 4 × (Fin k × Fin k) ≃ ZMod n × ZMod n :=
    Equiv.ofBijective _ (orbitCell_bijective hk)
  have hcard : n ^ 2 / 4 = k * k := by
    have hs : n ^ 2 = k * k * 4 := by rw [hk]; ring
    simp [hs]
  rw [fixedTilingCount, Fintype.card_congr (fixedTilingsEquivFour (cellR3 n) σ hσ e
    (orbitCell_next n k)), Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, hcard]

end

end MetaMathlibExt
