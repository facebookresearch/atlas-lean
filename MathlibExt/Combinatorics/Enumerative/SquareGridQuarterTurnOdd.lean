/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridReflectionTilings
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Quarter-turns of an odd square grid

The center is fixed. The sector `x < k`, `y ≤ k` of the `(2k+1) × (2k+1)` grid meets
all other rotation orbits exactly once. A fixed tiling is determined by a tile fixed by
`σ` at the center and an arbitrary tile at each of these representatives. Swapping the
coordinates conjugates the two rotations without changing the action on tiles.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24, Equation (11), pp. 15–16.
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
-/

namespace MetaMathlibExt

/-- **Cell map of the quarter-turn r.** For a natural number $n$, the quarter-turn $r$ acts on the
pairs $(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (for $n \ge 1$, the cells
of the $n \times n$ grid) by $(x, y) \mapsto (-1 - y, x)$, that is,
$(x, y) \mapsto (n - 1 - y, x)$ modulo $n$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Setting. -/
@[expose] public def cellR (n : ℕ) (c : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (-1 - c.2, c.1)

/- Compute the forward turn without unfolding `cellR` at a call site. -/
public theorem cellR_apply (n : ℕ) (c : ZMod n × ZMod n) :
    cellR n c = (-1 - c.2, c.1) := rfl

/-- **Cell map of the three-quarter turn r³.** For a natural number $n$, the three-quarter turn
$r^3$ acts on the pairs $(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (for
$n \ge 1$, the cells of the $n \times n$ grid) by $(x, y) \mapsto (y, -1 - x)$, that is,
$(x, y) \mapsto (y, n - 1 - x)$ modulo $n$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Setting. -/
@[expose] public def cellR3 (n : ℕ) (c : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (c.2, -1 - c.1)

/- Compute the inverse turn without unfolding `cellR3` at a call site. -/
public theorem cellR3_apply (n : ℕ) (c : ZMod n × ZMod n) :
    cellR3 n c = (c.2, -1 - c.1) := rfl

/-- **Swap conjugates the inverse quarter-turn to the forward turn.** Swapping the coordinates
of the inverse quarter-turn of a cell equals applying the forward quarter-turn to the swapped
cell. -/
public theorem prodComm_cellR3 (n : ℕ) (c : ZMod n × ZMod n) :
    Equiv.prodComm (ZMod n) (ZMod n) (cellR3 n c) =
      cellR n (Equiv.prodComm (ZMod n) (ZMod n) c) := by
  simp only [cellR3_apply, cellR_apply, Equiv.prodComm_apply, Prod.swap]

/-- **Transport of fixed tilings.** A bijection intertwining two cell maps induces a bijection
of the tilings fixed by those cell maps with the same tile permutation. -/
public def fixedTilingsCongr {A B T : Type*} (e : A ≃ B) (f : A → A) (g : B → B)
    (h : ∀ a, e (f a) = g (e a)) (σ : Equiv.Perm T) :
    {F : A → T // ∀ a, F (f a) = σ (F a)} ≃ {F : B → T // ∀ b, F (g b) = σ (F b)} := by
  refine Equiv.subtypeEquiv (Equiv.arrowCongr e (Equiv.refl T)) ?_
  intro F
  change (∀ a, F (f a) = σ (F a)) ↔ ∀ b, F (e.symm (g b)) = σ (F (e.symm b))
  constructor
  · intro hF b
    have hb : e.symm (g b) = f (e.symm b) := by
      apply e.injective
      rw [e.apply_symm_apply, h, e.apply_symm_apply]
    rw [hb]
    exact hF _
  · intro hF a
    simpa only [← h, e.symm_apply_apply] using hF (e a)

namespace OddQuarterTurn

private abbrev Board (k : ℕ) := Fin (2 * k + 1) × Fin (2 * k + 1)
private abbrev Sector (k : ℕ) := Fin k × Fin (k + 1)

private def turn {k : ℕ} (c : Board k) : Board k := (c.2.rev, c.1)

private theorem turn_injective (k : ℕ) : Function.Injective (@turn k) := by
  intro a b h
  exact Prod.ext (congrArg Prod.snd h) (by simpa [turn] using congrArg (Fin.rev ∘ Prod.fst) h)

private theorem turn_four (k : ℕ) (c : Board k) : turn^[4] c = c := by
  change (c.1.rev.rev, c.2.rev.rev) = c
  simp

private def middle (k : ℕ) : Fin (2 * k + 1) := ⟨k, by omega⟩

private def seed {k : ℕ} (a : Sector k) : Board k :=
  (a.1.castLE (by omega), a.2.castLE (by omega))

private theorem seed_injective (k : ℕ) : Function.Injective (@seed k) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg (fun c : Board k => c.1.val) h))
    (Fin.ext (congrArg (fun c : Board k => c.2.val) h))

private def orbitCell {k : ℕ} (i : Fin 4) (a : Sector k) : Board k := turn^[i.val] (seed a)

-- The coordinate inequalities distinguish the four rotated sectors and the center.
private def sectorIndex {k : ℕ} (c : Board k) : Option (Fin 4) :=
  if c.1.val < k ∧ c.2.val ≤ k then some 0
  else if k ≤ c.1.val ∧ c.2.val < k then some 1
  else if k < c.1.val ∧ k ≤ c.2.val then some 2
  else if c.1.val = k ∧ c.2.val = k then none
  else some 3

private theorem sectorIndex_center (k : ℕ) : sectorIndex (middle k, middle k) = none := by
  simp [sectorIndex, middle]

private theorem sectorIndex_orbit {k : ℕ} (i : Fin 4) (a : Sector k) :
    sectorIndex (orbitCell i a) = some i := by
  have hx := a.1.isLt
  have hy := a.2.isLt
  fin_cases i <;>
    simp only [orbitCell, sectorIndex, Function.iterate_succ_apply', Function.iterate_zero_apply,
      turn, seed, Fin.val_castLE, Fin.val_rev, Fin.rev_rev] <;>
    split_ifs <;> first | rfl | (exfalso; omega) | simp_all

private def boardCell (k : ℕ) : Unit ⊕ (Fin 4 × Sector k) → Board k
  | .inl _ => (middle k, middle k)
  | .inr (i, a) => orbitCell i a

private theorem boardCell_injective (k : ℕ) : Function.Injective (boardCell k) := by
  rintro (_ | ⟨i, a⟩) (_ | ⟨j, b⟩) h
  · rfl
  · have h' := congrArg sectorIndex h
    simp only [boardCell, sectorIndex_center, sectorIndex_orbit, reduceCtorEq] at h'
  · have h' := congrArg sectorIndex h
    simp only [boardCell, sectorIndex_center, sectorIndex_orbit, reduceCtorEq] at h'
  · have h' := congrArg sectorIndex h
    simp only [boardCell, sectorIndex_orbit, Option.some.injEq] at h'
    subst j
    have hab := ((turn_injective k).iterate i.val).comp (seed_injective k) h
    rw [hab]

private theorem board_size (k : ℕ) : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by
  ring

private noncomputable def boardEquiv (k : ℕ) : Unit ⊕ (Fin 4 × Sector k) ≃ Board k :=
  Equiv.ofBijective (boardCell k) <|
    (Fintype.bijective_iff_injective_and_card _).2 ⟨boardCell_injective k, by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
      rw [← pow_two, board_size, Nat.add_comm, ← Nat.mul_assoc]⟩

private def step {A : Type*} : Unit ⊕ (Fin 4 × A) → Unit ⊕ (Fin 4 × A)
  | .inl u => .inl u
  | .inr (i, a) => .inr (i + 1, a)

private theorem boardCell_step (k : ℕ) (c : Unit ⊕ (Fin 4 × Sector k)) :
    boardCell k (step c) = turn (boardCell k c) := by
  rcases c with _ | ⟨i, a⟩
  · change (middle k, middle k) = ((middle k).rev, middle k)
    refine Prod.ext (Fin.ext ?_) rfl
    simp [middle, Fin.val_rev]
    omega
  · change turn^[(i + 1).val] (seed a) = turn (turn^[i.val] (seed a))
    have hi : (i + 1).val = (i.val + 1) % 4 := rfl
    by_cases h : i.val + 1 = 4
    · have h' : i.val = 3 := by omega
      rw [hi, h, h', show 4 % 4 = 0 by decide, Function.iterate_zero_apply]
      exact (turn_four k (seed a)).symm
    · rw [hi, Nat.mod_eq_of_lt (by omega), Function.iterate_succ_apply']

-- A free choice at phase zero propagates along each four-cycle.
private def cycleTilingsEquiv {A T : Type*} (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) :
    {F : Unit ⊕ (Fin 4 × A) → T // ∀ c, F (step c) = σ (F c)} ≃
      ((A → T) × {t : T // σ t = t}) := by
  let extend (data : (A → T) × {t : T // σ t = t}) : Unit ⊕ (Fin 4 × A) → T :=
    Sum.elim (fun _ => data.2.val) (fun (i, a) => (σ ^ i.val) (data.1 a))
  refine
    { toFun := fun F => (fun a => F.val (.inr (0, a)), ⟨F.val (.inl ()), (F.prop _).symm⟩)
      invFun := fun data => ⟨extend data, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro (_ | ⟨i, a⟩)
    · exact data.2.prop.symm
    · change (σ ^ (i + 1).val) (data.1 a) = σ ((σ ^ i.val) (data.1 a))
      have hi : (i + 1).val = (i.val + 1) % 4 := rfl
      rw [hi, ← Equiv.Perm.mul_apply, ← pow_succ']
      by_cases h : i.val + 1 = 4
      · simp [h, hσ]
      · rw [Nat.mod_eq_of_lt (by omega)]
  · intro F
    apply Subtype.ext
    funext c
    rcases c with _ | ⟨i, a⟩
    · rfl
    · change (σ ^ i.val) (F.val (.inr (0, a))) = F.val (.inr (i, a))
      have h (j : ℕ) (hj : j < 4) :
          F.val (.inr (⟨j, hj⟩, a)) = (σ ^ j) (F.val (.inr (0, a))) := by
        induction j with
        | zero => simp
        | succ j ih =>
          have hj' : j < 4 := by omega
          have e : (⟨j, hj'⟩ : Fin 4) + 1 = ⟨j + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
          rw [pow_succ', Equiv.Perm.mul_apply, ← ih hj']
          simpa only [step, e] using F.prop (.inr (⟨j, hj'⟩, a))
      exact (h i.val i.isLt).symm
  · rintro ⟨f, t⟩
    exact Prod.ext (funext fun a => by simp [extend]) (Subtype.ext rfl)

private theorem count_turn {T : Type*} [Fintype T] [DecidableEq T] (k : ℕ)
    (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) :
    fixedTilingCount (cellR (2 * k + 1)) σ =
      Fintype.card T ^ (((2 * k + 1) ^ 2 - 1) / 4) * tileFixedCount σ 1 := by
  have hrev (x : Fin (2 * k + 1)) : -1 - x = x.rev := by
    rw [← Fin.last_sub, show (-1 : Fin (2 * k + 1)) = Fin.last (2 * k) from
      Fin.ext Fin.coe_neg_one]
  unfold fixedTilingCount
  change Fintype.card {F : Board k → T // ∀ c, F (-1 - c.2, c.1) = σ (F c)} = _
  simp_rw [hrev]
  change Fintype.card {F : Board k → T // ∀ c, F (turn c) = σ (F c)} = _
  rw [Fintype.card_congr ((fixedTilingsCongr (boardEquiv k) step turn
      (boardCell_step k) σ).symm.trans (cycleTilingsEquiv σ hσ)),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, board_size, Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  simp [tileFixedCount]

end OddQuarterTurn

/-- **Square-grid tilings fixed by the quarter-turn for odd $n$.** Let $n$ be an odd positive
integer, let $T$ be a finite set, let $\sigma$ be a permutation of $T$ with $\sigma^4 = 1$, and
write $t_\sigma$ for the number of elements $t \in T$ with $\sigma(t) = t$. Let $r$ be the
quarter-turn of the grid $(\mathbb{Z}/n\mathbb{Z})^2$ given by $r(x, y) = (-1 - y, x)$. Then the
number of maps $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r(c)) = \sigma(F(c))$ for every
cell $c$ is $|T|^{(n^2 - 1)/4} \cdot t_\sigma$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_r_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (hodd : Odd n) :
    fixedTilingCount (cellR n) σ =
      Fintype.card T ^ ((n ^ 2 - 1) / 4) * tileFixedCount σ 1 := by
  obtain ⟨k, rfl⟩ := hodd
  exact OddQuarterTurn.count_turn k σ hσ

/-- **Square-grid tilings fixed by the rotation $r^3$, odd $n$.** Let $n$ be an odd positive
integer, let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^4 = 1$. Let $r^3$ be the cell map $(x, y) \mapsto (y, -1-x)$ of the $n \times n$ grid
$(\mathbb{Z}/n\mathbb{Z})^2$. Then the number of tilings $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$
with $F(r^3(c)) = \sigma(F(c))$ for every cell $c$ equals $|T|^{(n^2-1)/4} \, t$, where $t$ is the
number of designs in $T$ fixed by $\sigma$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_r3_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (hodd : Odd n) :
    fixedTilingCount (cellR3 n) σ =
      Fintype.card T ^ ((n ^ 2 - 1) / 4) * tileFixedCount σ 1 := by
  calc
    fixedTilingCount (cellR3 n) σ = fixedTilingCount (cellR n) σ :=
      fixedTilingCount_congr (fixedTilingsCongr (Equiv.prodComm (ZMod n) (ZMod n))
        (cellR3 n) (cellR n) (prodComm_cellR3 n) σ)
    _ = _ := squareGrid_r_odd n σ hσ hodd

end MetaMathlibExt
