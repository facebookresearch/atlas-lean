/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.CutAndChoose
import Mathlib.MeasureTheory.Measure.Real

/-!
# Robertson–Webb cuts inside an interval, and equal trisections

Building blocks for the Selfridge–Conway protocol on the cake `[0, 1]`, for Robertson–Webb
valuations (`MathlibExt.GameTheory.FairDivision.RobertsonWebb.RWValuation`).

* `RWValuation.cutFrom V x α` is the Robertson–Webb cut response `V.cut x α`, made total by a
  fallback that is never used under the hypotheses of the lemmas. If `0 ≤ x ≤ y ≤ 1` and
  `0 ≤ α ≤ V.eval x y`, the response lies in `[x, y]` and `(x, V.cutFrom x α]` has value `α`
  (`RWValuation.cutFrom_spec_of_le`): the cut never leaves the interval it was asked about.
  These cut lemmas, and the evaluation facts `RWValuation.eval_nonneg`,
  `RWValuation.eval_self` and `RWValuation.eval_mono_right`, are stated for any
  Robertson–Webb valuation in the `RWValuation` namespace; the rest of the file is specific to
  Selfridge–Conway.
* `cell c l r` is the interval `[l, r]` when `c` is `true` and `(l, r]` otherwise. Every piece
  of the protocol is a cell; only a piece starting at the left end `0` of the cake is closed.
* `ThreePieces` is an interval cut at two points into three consecutive cells. When the points
  are ordered, the three cells are pairwise disjoint, measurable, and cover the whole interval
  (`ThreePieces.iUnion_piece`, `ThreePieces.pairwise_disjoint_piece`).
* `trisection V c x y` cuts the interval from `x` to `y` with two Robertson–Webb cut queries,
  `cut(x, t/3)` and then `cut(x₁, t/3)` from the first answer, where `t = V.eval x y`. Each of
  the three cells is worth exactly `t / 3` to `V` (`measureReal_trisection_piece`). An equal
  trisection of the cake is the special case `x = 0`, `y = 1`, with value `1/3` per piece.

No trisection oracle is assumed: both cut points are answers of `RWValuation.cut`.

## References

* A. D. Procaccia, *Cake Cutting Algorithms*, in F. Brandt, V. Conitzer, U. Endriss, J. Lang
  and A. D. Procaccia (eds.), *Handbook of Computational Social Choice*, Cambridge University
  Press, 2016, Chapter 13, §13.3.3, pp. 315–316 (the Selfridge–Conway protocol) and §13.4
  (Robertson–Webb queries).
* S. J. Brams and A. D. Taylor, *An envy-free cake division protocol*, American Mathematical
  Monthly 102 (1995), 9–18.
-/

@[expose] public section

set_option autoImplicit false

open Function MeasureTheory Set

namespace MathlibExt.GameTheory.FairDivision.RobertsonWebb

/-! ### Evaluation queries -/

/-- Evaluation queries are nonnegative. -/
theorem RWValuation.eval_nonneg (V : RWValuation) (x y : ℝ) : 0 ≤ V.eval x y :=
  measureReal_nonneg

/-- The empty interval `(x, x]` has value zero. -/
theorem RWValuation.eval_self (V : RWValuation) (x : ℝ) : V.eval x x = 0 := by
  simp [RWValuation.eval]

/-- Evaluation queries are monotone in the right endpoint. For `y < x` the left side is the value
of the empty interval `(x, y]`. -/
theorem RWValuation.eval_mono_right (V : RWValuation) {x y z : ℝ} (hyz : y ≤ z) :
    V.eval x y ≤ V.eval x z := by
  have := V.probability
  exact measureReal_mono (Ioc_subset_Ioc_right hyz)

/-! ### Cut queries inside an interval -/

/-- The Robertson–Webb cut response `V.cut x α`, the least `z ∈ [x, 1]` with
`V.eval x z = α`, whenever `x ∈ [0, 1]` and `0 ≤ α ≤ V.eval x 1`. Outside that range the
query is not asked, and the value `x` is a fallback that no lemma below uses. -/
noncomputable def RWValuation.cutFrom (V : RWValuation) (x α : ℝ) : ℝ :=
  if h : x ∈ Icc (0 : ℝ) 1 ∧ α ∈ Icc (0 : ℝ) (V.eval x 1) then V.cut x α h.1 h.2 else x

/-- `V.cutFrom` is the cut response on the range where the cut query is asked. -/
theorem RWValuation.cutFrom_eq_cut (V : RWValuation) {x α : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hα : α ∈ Icc (0 : ℝ) (V.eval x 1)) : V.cutFrom x α = V.cut x α hx hα := by
  unfold RWValuation.cutFrom
  exact dite_eq_left ⟨hx, hα⟩

/-- `V.cutFrom x α` is the least point of `[x, 1]` at which `(x, ·]` is worth `α`. -/
theorem RWValuation.isLeast_cutFrom (V : RWValuation) {x α : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hα : α ∈ Icc (0 : ℝ) (V.eval x 1)) :
    IsLeast {z ∈ Icc x 1 | V.eval x z = α} (V.cutFrom x α) := by
  rw [V.cutFrom_eq_cut hx hα]
  exact V.cut_spec x α hx hα

/-- **A cut inside an interval stays inside it.** If `0 ≤ x ≤ y ≤ 1` and
`0 ≤ α ≤ V.eval x y`, the cut response `V.cutFrom x α` lies in `[x, y]` and
`(x, V.cutFrom x α]` is worth `α`. -/
theorem RWValuation.cutFrom_spec_of_le (V : RWValuation) {x y α : ℝ} (hx0 : 0 ≤ x)
    (hxy : x ≤ y) (hy1 : y ≤ 1) (hα0 : 0 ≤ α) (hαy : α ≤ V.eval x y) :
    x ≤ V.cutFrom x α ∧ V.cutFrom x α ≤ y ∧ V.eval x (V.cutFrom x α) = α := by
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hxy.trans hy1⟩
  have hα : α ∈ Icc (0 : ℝ) (V.eval x 1) := ⟨hα0, hαy.trans (V.eval_mono_right hy1)⟩
  have hL := V.isLeast_cutFrom hx hα
  obtain ⟨⟨hc, hc1⟩, hceval⟩ := hL.1
  refine ⟨hc, ?_, hceval⟩
  by_contra hcy
  replace hcy := lt_of_not_ge hcy
  rcases lt_or_eq_of_le hαy with hlt | heq
  · have hmono := V.eval_mono_right (x := x) hcy.le
    linarith
  · have hymem : y ∈ {z ∈ Icc x 1 | V.eval x z = α} := ⟨⟨hxy, hy1⟩, heq.symm⟩
    have hle := hL.2 hymem
    linarith

end MathlibExt.GameTheory.FairDivision.RobertsonWebb

open MathlibExt.GameTheory.FairDivision.RobertsonWebb

namespace MathlibExt.GameTheory.FairDivision.SelfridgeConway

/-! ### Cells -/

/-- The interval `[l, r]` when `c` is `true`, and `(l, r]` when `c` is `false`. -/
def cell (c : Bool) (l r : ℝ) : Set ℝ :=
  if c then Icc l r else Ioc l r

@[simp] theorem cell_true (l r : ℝ) : cell true l r = Icc l r := rfl

@[simp] theorem cell_false (l r : ℝ) : cell false l r = Ioc l r := rfl

theorem measurableSet_cell (c : Bool) (l r : ℝ) : MeasurableSet (cell c l r) := by
  cases c
  · exact measurableSet_Ioc
  · exact measurableSet_Icc

/-- A cell from `l` to `r` is worth `V.eval l r`, whether or not it contains `l`. -/
theorem measureReal_cell (V : RWValuation) (c : Bool) (l r : ℝ) :
    V.measure.real (cell c l r) = V.eval l r := by
  cases c
  · rfl
  · exact V.measureReal_Icc l r

/-- Every point of a cell from `l` to `r` lies in `[l, r]`. -/
theorem cell_subset_Icc (c : Bool) (l r : ℝ) : cell c l r ⊆ Icc l r := by
  cases c
  · exact Ioc_subset_Icc_self
  · exact subset_rfl

/-- A point of `(l, r]` lies in every cell from `l` to `r`. -/
theorem Ioc_subset_cell (c : Bool) (l r : ℝ) : Ioc l r ⊆ cell c l r := by
  cases c
  · exact subset_rfl
  · exact Ioc_subset_Icc_self

/-- Shrinking the right end shrinks a cell. -/
theorem cell_subset_cell (c : Bool) {l m r : ℝ} (hmr : m ≤ r) : cell c l m ⊆ cell c l r := by
  cases c
  · exact Ioc_subset_Ioc le_rfl hmr
  · exact Icc_subset_Icc le_rfl hmr

/-- A cell ending at `m` and `(m, r]` are disjoint. -/
theorem disjoint_cell_Ioc (c : Bool) (l m r : ℝ) : Disjoint (cell c l m) (Ioc m r) := by
  rw [disjoint_left]
  intro t ht ht'
  have h1 := (cell_subset_Icc c l m ht).2
  have h2 := ht'.1
  linarith

/-- Splitting a cell at an inner point `m`: the cell up to `m` and `(m, r]`. -/
theorem cell_union_Ioc (c : Bool) {l m r : ℝ} (hlm : l ≤ m) (hmr : m ≤ r) :
    cell c l m ∪ Ioc m r = cell c l r := by
  cases c
  · exact Ioc_union_Ioc_eq_Ioc hlm hmr
  · exact Icc_union_Ioc_eq_Icc hlm hmr

/-! ### Three consecutive pieces -/

/-- An interval from `x₀` to `x₃`, closed at `x₀` exactly when `closedLeft` holds, cut at `x₁`
and `x₂` into three consecutive cells. -/
structure ThreePieces where
  /-- Whether the first piece contains its left end `x₀`. -/
  closedLeft : Bool
  /-- The left end of the interval. -/
  x₀ : ℝ
  /-- The first cut point. -/
  x₁ : ℝ
  /-- The second cut point. -/
  x₂ : ℝ
  /-- The right end of the interval. -/
  x₃ : ℝ

namespace ThreePieces

variable (D : ThreePieces)

/-- The left ends of the three pieces. -/
def left : Fin 3 → ℝ := ![D.x₀, D.x₁, D.x₂]

/-- The right ends of the three pieces. -/
def right : Fin 3 → ℝ := ![D.x₁, D.x₂, D.x₃]

/-- Whether each piece contains its left end: only the first piece can. -/
def closed : Fin 3 → Bool := ![D.closedLeft, false, false]

/-- The `k`-th piece. -/
def piece (k : Fin 3) : Set ℝ :=
  cell (D.closed k) (D.left k) (D.right k)

/-- The interval being divided. -/
def whole : Set ℝ :=
  cell D.closedLeft D.x₀ D.x₃

/-- The two cut points lie, in order, between the two ends. -/
def IsOrdered : Prop :=
  D.x₀ ≤ D.x₁ ∧ D.x₁ ≤ D.x₂ ∧ D.x₂ ≤ D.x₃

@[simp] theorem left_zero : D.left 0 = D.x₀ := rfl
@[simp] theorem left_one : D.left 1 = D.x₁ := rfl
@[simp] theorem left_two : D.left 2 = D.x₂ := rfl
@[simp] theorem right_zero : D.right 0 = D.x₁ := rfl
@[simp] theorem right_one : D.right 1 = D.x₂ := rfl
@[simp] theorem right_two : D.right 2 = D.x₃ := rfl
@[simp] theorem closed_zero : D.closed 0 = D.closedLeft := rfl
@[simp] theorem closed_one : D.closed 1 = false := rfl
@[simp] theorem closed_two : D.closed 2 = false := rfl

theorem piece_zero : D.piece 0 = cell D.closedLeft D.x₀ D.x₁ := rfl
theorem piece_one : D.piece 1 = Ioc D.x₁ D.x₂ := rfl
theorem piece_two : D.piece 2 = Ioc D.x₂ D.x₃ := rfl

variable {D}

theorem x₀_le_left (h : D.IsOrdered) (k : Fin 3) : D.x₀ ≤ D.left k := by
  obtain ⟨h1, h2, h3⟩ := h
  fin_cases k <;> simp <;> linarith

theorem left_le_right (h : D.IsOrdered) (k : Fin 3) : D.left k ≤ D.right k := by
  obtain ⟨h1, h2, h3⟩ := h
  fin_cases k <;> simp <;> linarith

theorem right_le_x₃ (h : D.IsOrdered) (k : Fin 3) : D.right k ≤ D.x₃ := by
  obtain ⟨h1, h2, h3⟩ := h
  fin_cases k <;> simp <;> linarith

theorem measurableSet_piece (D : ThreePieces) (k : Fin 3) : MeasurableSet (D.piece k) :=
  measurableSet_cell _ _ _

/-- The `k`-th piece is worth the evaluation query on its two ends. -/
theorem measureReal_piece (V : RWValuation) (D : ThreePieces) (k : Fin 3) :
    V.measure.real (D.piece k) = V.eval (D.left k) (D.right k) :=
  measureReal_cell V _ _ _

/-- The three pieces cover the divided interval. -/
theorem iUnion_piece (h : D.IsOrdered) : ⋃ k, D.piece k = D.whole := by
  obtain ⟨h1, h2, h3⟩ := h
  have hU : ⋃ k, D.piece k = (D.piece 0 ∪ D.piece 1) ∪ D.piece 2 := by
    ext t
    simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, or_assoc]
  rw [hU, piece_zero, piece_one, piece_two, cell_union_Ioc _ h1 h2,
    cell_union_Ioc _ (h1.trans h2) h3]
  rfl

/-- Each piece lies in the divided interval. -/
theorem piece_subset_whole (h : D.IsOrdered) (k : Fin 3) : D.piece k ⊆ D.whole := by
  rw [← iUnion_piece h]
  exact subset_iUnion D.piece k

/-- The three pieces are pairwise disjoint as soon as the two cut points are ordered. -/
theorem pairwise_disjoint_piece (h : D.x₁ ≤ D.x₂) : Pairwise (Disjoint on D.piece) := by
  have h01 : Disjoint (D.piece 0) (D.piece 1) := disjoint_cell_Ioc _ _ _ _
  have h12 : Disjoint (D.piece 1) (D.piece 2) := disjoint_cell_Ioc false _ _ _
  have h02 : Disjoint (D.piece 0) (D.piece 2) :=
    (disjoint_cell_Ioc D.closedLeft D.x₀ D.x₁ D.x₃).mono_right (Ioc_subset_Ioc_left h)
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact h01 | exact h12 | exact h02 | exact h01.symm | exact h12.symm | exact h02.symm

end ThreePieces

/-! ### Equal trisection by two cut queries -/

/-- The first cut of a trisection: the cut response `cut(x, V.eval x y / 3)`. -/
noncomputable def trisect₁ (V : RWValuation) (x y : ℝ) : ℝ :=
  V.cutFrom x (V.eval x y / 3)

/-- The second cut of a trisection: the cut response `cut(x₁, V.eval x y / 3)` from the first
cut `x₁ = trisect₁ V x y`. -/
noncomputable def trisect₂ (V : RWValuation) (x y : ℝ) : ℝ :=
  V.cutFrom (trisect₁ V x y) (V.eval x y / 3)

/-- The trisection of the interval from `x` to `y` by `V`, closed at `x` exactly when `c`
holds. -/
noncomputable def trisection (V : RWValuation) (c : Bool) (x y : ℝ) : ThreePieces :=
  ⟨c, x, trisect₁ V x y, trisect₂ V x y, y⟩

/-- **Equal trisection.** For `0 ≤ x ≤ y ≤ 1`, the two cut responses are ordered inside
`[x, y]` and split `(x, y]` into three parts each worth one third of its value. -/
theorem trisect_spec (V : RWValuation) {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    x ≤ trisect₁ V x y ∧ trisect₁ V x y ≤ trisect₂ V x y ∧ trisect₂ V x y ≤ y ∧
      V.eval x (trisect₁ V x y) = V.eval x y / 3 ∧
      V.eval (trisect₁ V x y) (trisect₂ V x y) = V.eval x y / 3 ∧
      V.eval (trisect₂ V x y) y = V.eval x y / 3 := by
  set t := V.eval x y with ht
  have ht0 : 0 ≤ t := V.eval_nonneg x y
  obtain ⟨ha1, ha2, ha3⟩ :=
    V.cutFrom_spec_of_le hx0 hxy hy1 (α := t / 3) (by positivity) (by linarith)
  have hsplit1 := V.eval_add_eval ha1 ha2
  change x ≤ trisect₁ V x y at ha1
  change trisect₁ V x y ≤ y at ha2
  change V.eval x (trisect₁ V x y) = t / 3 at ha3
  change V.eval x (trisect₁ V x y) + V.eval (trisect₁ V x y) y = t at hsplit1
  obtain ⟨hb1, hb2, hb3⟩ :=
    V.cutFrom_spec_of_le (hx0.trans ha1) ha2 hy1 (α := t / 3) (by positivity) (by linarith)
  change trisect₁ V x y ≤ trisect₂ V x y at hb1
  change trisect₂ V x y ≤ y at hb2
  change V.eval (trisect₁ V x y) (trisect₂ V x y) = t / 3 at hb3
  have hsplit2 := V.eval_add_eval hb1 hb2
  refine ⟨ha1, hb1, hb2, ha3, hb3, ?_⟩
  linarith

/-- The trisection of `[x, y]` (or `(x, y]`) is ordered. -/
theorem trisection_isOrdered (V : RWValuation) (c : Bool) {x y : ℝ} (hx0 : 0 ≤ x)
    (hxy : x ≤ y) (hy1 : y ≤ 1) : (trisection V c x y).IsOrdered := by
  obtain ⟨h1, h2, h3, -⟩ := trisect_spec V hx0 hxy hy1
  exact ⟨h1, h2, h3⟩

/-- Each piece of `V`'s trisection of the interval from `x` to `y` is worth exactly one third
of `V.eval x y` to `V`. -/
theorem measureReal_trisection_piece (V : RWValuation) (c : Bool) {x y : ℝ} (hx0 : 0 ≤ x)
    (hxy : x ≤ y) (hy1 : y ≤ 1) (k : Fin 3) :
    V.measure.real ((trisection V c x y).piece k) = V.eval x y / 3 := by
  obtain ⟨-, -, -, h1, h2, h3⟩ := trisect_spec V hx0 hxy hy1
  rw [ThreePieces.measureReal_piece]
  fin_cases k
  · exact h1
  · exact h2
  · exact h3

/-- The divided interval of a trisection. -/
theorem trisection_whole (V : RWValuation) (c : Bool) (x y : ℝ) :
    (trisection V c x y).whole = cell c x y := rfl

/-- **Equal trisection of the cake.** Each piece of `V`'s trisection of `[0, 1]` is worth `1/3`
to `V`. -/
theorem measureReal_trisection_cake (V : RWValuation) (k : Fin 3) :
    V.measure.real ((trisection V true 0 1).piece k) = 1 / 3 := by
  rw [measureReal_trisection_piece V true le_rfl zero_le_one le_rfl, V.eval_zero_one]

end MathlibExt.GameTheory.FairDivision.SelfridgeConway
