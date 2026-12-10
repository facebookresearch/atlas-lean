/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Toolkit

/-!
# Ladders: an edge of weight `2 ^ k - 1` from zero-one entries

A *ladder* of length `k ≥ 1` from a vertex `p` to a vertex `q` consists of vertices `a 0, …,
a (k - 1)` and `b 0, …, b (k - 1)`, each with a self-loop, and the edges `p → a 0`, `a j → q`,
`a j → a (j + 1)`, `a j → b j` and `b j → a (j + 1)` for `j + 1 < k`. The vertex `a j` has
`2 ^ (k - j) - 1` paths to `q`. Eliminating the ladder vertices one by one, the permanent equals
that of the matrix in which the ladder vertices are isolated and the entry `(p, q)` is increased
by `2 ^ k - 1`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Equiv Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R]

/-- **Ladder specification.** The function `lv` locates the ladder vertices: `lv x = some (j,
false)` for `x = a j` and `lv x = some (j, true)` for `x = b j`, with `j < k`; `p` and `q` are not
ladder vertices. The rows of the ladder vertices and their columns outside the ladder are those
of a ladder of length `k` from `p` to `q`. -/
structure LadderSpec (M : Matrix ι ι R) (lv : ι → Option (ℕ × Bool)) (k : ℕ) (p q : ι) :
    Prop where
  lt : ∀ x j c, lv x = some (j, c) → j < k
  ex : ∀ j c, j < k → ∃ x, lv x = some (j, c)
  inj : ∀ x y, lv x = lv y → lv x ≠ none → x = y
  hp : lv p = none
  hq : lv q = none
  rowA : ∀ x j, lv x = some (j, false) → ∀ y, M x y =
    (if y = x then 1 else 0) + (if y = q then 1 else 0) +
    (if lv y = some (j + 1, false) then 1 else 0) +
    (if lv y = some (j, true) ∧ j + 1 < k then 1 else 0)
  rowB : ∀ x j, lv x = some (j, true) → ∀ y, M x y =
    (if y = x then 1 else 0) + (if lv y = some (j + 1, false) then 1 else 0)
  col : ∀ x y j c, lv x = none → lv y = some (j, c) →
    M x y = if x = p ∧ c = false ∧ j = 0 then 1 else 0

/-- Ladder vertices eliminated after `n` steps, in the order `a 0, b 0, a 1, b 1, …`: the vertex
`a i` has rank `2 i`, the vertex `b i` rank `2 i + 1`. -/
def ladderGone (lv : ι → Option (ℕ × Bool)) (n : ℕ) (x : ι) : Prop :=
  match lv x with
  | none => False
  | some (i, c) => 2 * i + (if c then 1 else 0) < n

instance (lv : ι → Option (ℕ × Bool)) (n : ℕ) (x : ι) : Decidable (ladderGone lv n x) := by
  unfold ladderGone
  split <;> infer_instance

variable {M : Matrix ι ι R} {lv : ι → Option (ℕ × Bool)} {k : ℕ} {p q : ι}

omit [Fintype ι] [DecidableEq ι] in
theorem ladderGone_none {n : ℕ} {x : ι} (hx : lv x = none) : ¬ ladderGone lv n x := by
  unfold ladderGone; rw [hx]; simp

omit [Fintype ι] [DecidableEq ι] in
theorem ladderGone_some {n i : ℕ} {c : Bool} {x : ι} (hx : lv x = some (i, c)) :
    ladderGone lv n x ↔ 2 * i + (if c then 1 else 0) < n := by
  unfold ladderGone; rw [hx]

/-- **Row of `p` before eliminating `a j`:** weight `2 ^ j` to `a j` and `M p q + 2 ^ j - 1` to
`q`. -/
def ladderRowA (M : Matrix ι ι R) (lv : ι → Option (ℕ × Bool)) (p q : ι) (j : ℕ) (y : ι) : R :=
  if y = q then M p q + ((2 : R) ^ j - 1) else
    (lv y).elim (M p y) fun ic => if ic = (j, false) then (2 : R) ^ j else 0

/-- **Row of `p` before eliminating `b j`:** weight `2 ^ j` to `a (j + 1)` and to `b j`, and
`M p q + 2 ^ (j + 1) - 1` to `q`. -/
def ladderRowB (M : Matrix ι ι R) (lv : ι → Option (ℕ × Bool)) (k : ℕ) (p q : ι) (j : ℕ)
    (y : ι) : R :=
  if y = q then M p q + ((2 : R) ^ (j + 1) - 1) else
    (lv y).elim (M p y) fun ic =>
      if ic = (j + 1, false) ∨ (ic = (j, true) ∧ j + 1 < k) then (2 : R) ^ j else 0

/-- **Stage `n` of the elimination:** the eliminated ladder vertices are isolated, row `p` is `r`
outside them, and the other entries are those of `M`. -/
def ladderStage (M : Matrix ι ι R) (lv : ι → Option (ℕ × Bool)) (p : ι) (n : ℕ) (r : ι → R) :
    Matrix ι ι R :=
  Matrix.of fun x y => if ladderGone lv n x ∨ ladderGone lv n y then (if x = y then 1 else 0)
    else if x = p then r y else M x y

omit [Fintype ι] in
theorem LadderSpec.ne_of_lv (_h : LadderSpec M lv k p q) {x y : ι} (hxy : lv x ≠ lv y) :
    x ≠ y :=
  fun e => hxy (e ▸ rfl)

omit [Fintype ι] in
theorem LadderSpec.eq_of_lv (h : LadderSpec M lv k p q) {x y : ι} {j : ℕ} {c : Bool}
    (hx : lv x = some (j, c)) (hy : lv y = some (j, c)) : x = y :=
  h.inj x y (hx.trans hy.symm) (by simp [hx])

omit [Fintype ι] in
theorem LadderSpec.eq_iff (h : LadderSpec M lv k p q) {z : ι} {j : ℕ} {c : Bool}
    (hz : lv z = some (j, c)) (x : ι) : x = z ↔ lv x = some (j, c) :=
  ⟨fun e => e ▸ hz, fun e => h.eq_of_lv e hz⟩

omit [Fintype ι] in
theorem LadderSpec.start (h : LadderSpec M lv k p q) :
    M = ladderStage M lv p 0 (ladderRowA M lv p q 0) := by
  ext x y
  simp only [ladderStage, Matrix.of_apply]
  have hg : ∀ z, ¬ ladderGone lv 0 z := fun z => by
    unfold ladderGone; split <;> simp
  rw [ite_eq_right (by simp [hg])]
  by_cases hxp : x = p
  · rw [ite_eq_left hxp, hxp]
    simp only [ladderRowA, pow_zero, sub_self, add_zero]
    by_cases hyq : y = q
    · rw [ite_eq_left hyq, hyq]
    · rw [ite_eq_right hyq]
      rcases hy : lv y with _ | ⟨i, c⟩
      · rfl
      · rw [h.col p y i c h.hp hy]
        simp only [Option.elim_some, true_and, Prod.mk.injEq]
        exact if_congr and_comm rfl rfl
  · rw [ite_eq_right hxp]

omit [Fintype ι] in
theorem LadderSpec.gone_succ (h : LadderSpec M lv k p q) {n i : ℕ} {c : Bool} {x : ι}
    (hx : lv x = some (i, c)) (hn : 2 * i + (if c then 1 else 0) = n) (z : ι) :
    ladderGone lv (n + 1) z ↔ ladderGone lv n z ∨ z = x := by
  rw [h.eq_iff hx z]
  rcases hz : lv z with _ | ⟨i', c'⟩
  · simp [ladderGone_none hz]
  · rw [ladderGone_some hz, ladderGone_some hz]
    constructor
    · intro hlt
      by_cases hl : 2 * i' + (if c' then 1 else 0) < n
      · exact Or.inl hl
      · right
        cases c <;> cases c' <;> simp at hn hlt hl ⊢ <;> omega
    · rintro (hl | hl)
      · omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        omega


theorem LadderSpec.stepA (h : LadderSpec M lv k p q) (j : ℕ) (hj : j < k) :
    pm (ladderStage M lv p (2 * j) (ladderRowA M lv p q j)) =
      pm (ladderStage M lv p (2 * j + 1) (ladderRowB M lv k p q j)) := by
  obtain ⟨xa, hxa⟩ := h.ex j false hj
  have hp := h.hp
  have hq := h.hq
  have xap : xa ≠ p := h.ne_of_lv (by rw [hxa, hp]; simp)
  have xaq : xa ≠ q := h.ne_of_lv (by rw [hxa, hq]; simp)
  have gs := h.gone_succ hxa (n := 2 * j) (by simp)
  have gxa : ¬ ladderGone lv (2 * j) xa := by rw [ladderGone_some hxa]; simp
  have Mxa := h.rowA xa j hxa
  refine pm_elim_row_eq _ _ xa p xap (fun i hi hip => ?_) (fun i y hiy => ?_)
    (fun y hy => ?_) (fun i y hi hip hy => ?_)
  · -- the column of `xa`
    simp only [ladderStage, Matrix.of_apply, gxa, or_false, hip, ↓reduceIte]
    split_ifs with hgi
    · rfl
    · rcases hi' : lv i with _ | ⟨i', c'⟩
      · rw [h.col i xa j false hi' hxa]; simp [hip]
      · rw [ladderGone_some hi'] at hgi
        cases c' <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hgi
        · rw [h.rowA i i' hi' xa]
          simp [hxa, xaq, Ne.symm hi]
          omega
        · rw [h.rowB i i' hi' xa]
          have : ¬ lv xa = some (i' + 1, false) := by rw [hxa]; simp; omega
          simp [this, Ne.symm hi]
  · simp only [ladderStage, Matrix.of_apply]
    rw [ite_eq_left (by rcases hiy with rfl | rfl <;> simp [gs])]
  · have gp : ¬ ladderGone lv (2 * j) p := ladderGone_none hp
    have Sxx : ladderStage M lv p (2 * j) (ladderRowA M lv p q j) xa xa = 1 := by
      simp [ladderStage, gxa, xap, Mxa, xaq, hxa]
    have Spx : ladderStage M lv p (2 * j) (ladderRowA M lv p q j) p xa = 2 ^ j := by
      simp [ladderStage, gxa, gp, ladderRowA, xaq, hxa]
    rw [Sxx, Spx]
    simp only [ladderStage, Matrix.of_apply, gs, hy, or_false, gp, gxa, false_or, ↓reduceIte,
      xap, Ne.symm xap]
    by_cases hgy : ladderGone lv (2 * j) y
    · have hpy : p ≠ y := fun e => by subst e; exact gp hgy
      have hxy : xa ≠ y := Ne.symm hy
      simp [hgy, hpy, hxy]
    · simp only [hgy, ↓reduceIte, one_mul, Mxa, hy, ladderRowA, ladderRowB]
      by_cases hyq : y = q
      · subst hyq; simp [hq]; ring
      · rcases hy' : lv y with _ | ⟨i, c⟩
        · simp [hyq]
        · have hne : ¬ (i, c) = (j, false) := fun e => hy (h.eq_of_lv (by rw [hy', e]) hxa)
          simp only [hyq, ↓reduceIte, Option.elim_some, hne, add_zero, zero_add,
            Option.some.injEq]
          split_ifs <;> simp_all
  · simp only [ladderStage, Matrix.of_apply, gs, hy, hi, or_false, hip, ↓reduceIte]

theorem LadderSpec.stepB (h : LadderSpec M lv k p q) (j : ℕ) (hj : j < k) :
    pm (ladderStage M lv p (2 * j + 1) (ladderRowB M lv k p q j)) =
      pm (ladderStage M lv p (2 * (j + 1)) (ladderRowA M lv p q (j + 1))) := by
  obtain ⟨xb, hxb⟩ := h.ex j true hj
  have hp := h.hp
  have hq := h.hq
  have xbp : xb ≠ p := h.ne_of_lv (by rw [hxb, hp]; simp)
  have xbq : xb ≠ q := h.ne_of_lv (by rw [hxb, hq]; simp)
  have gs := h.gone_succ hxb (n := 2 * j + 1) (by simp)
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
  have gxb : ¬ ladderGone lv (2 * j + 1) xb := by rw [ladderGone_some hxb]; simp
  have Mxb := h.rowB xb j hxb
  refine pm_elim_row_eq _ _ xb p xbp (fun i hi hip => ?_) (fun i y hiy => ?_)
    (fun y hy => ?_) (fun i y hi hip hy => ?_)
  · simp only [ladderStage, Matrix.of_apply, gxb, or_false, hip, ↓reduceIte]
    split_ifs with hgi
    · rfl
    · rcases hi' : lv i with _ | ⟨i', c'⟩
      · rw [h.col i xb j true hi' hxb]; simp [hip]
      · rw [ladderGone_some hi'] at hgi
        cases c' <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hgi
        · rw [h.rowA i i' hi' xb]
          simp [hxb, xbq, Ne.symm hi]
          omega
        · rw [h.rowB i i' hi' xb]
          simp [hxb, Ne.symm hi]
  · simp only [ladderStage, Matrix.of_apply]
    rw [ite_eq_left (by rcases hiy with rfl | rfl <;> simp [gs])]
  · have gp : ¬ ladderGone lv (2 * j + 1) p := ladderGone_none hp
    have Sxx : ladderStage M lv p (2 * j + 1) (ladderRowB M lv k p q j) xb xb = 1 := by
      simp [ladderStage, gxb, xbp, Mxb, hxb]
    rw [Sxx]
    simp only [ladderStage, Matrix.of_apply, gs, hy, or_false, gp, gxb, false_or, ↓reduceIte,
      xbp, Ne.symm xbp]
    by_cases hgy : ladderGone lv (2 * j + 1) y
    · have hpy : p ≠ y := fun e => by subst e; exact gp hgy
      have hxy : xb ≠ y := Ne.symm hy
      simp [hgy, hpy, hxy]
    · simp only [hgy, ↓reduceIte, one_mul, Mxb, hy, ladderRowA, ladderRowB, xbq, hxb]
      by_cases hyq : y = q
      · subst hyq; simp [hq]
      · rcases hy' : lv y with _ | ⟨i, c⟩
        · simp [hyq]
        · have hne : ¬ (i, c) = (j, true) := fun e => hy (h.eq_of_lv (by rw [hy', e]) hxb)
          have hik := h.lt _ _ _ hy'
          simp only [hyq, ↓reduceIte, Option.elim_some, hne, Option.some.injEq]
          have h2 : (2 : R) ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
          split_ifs <;> simp_all
          omega
  · simp only [ladderStage, Matrix.of_apply, gs, hy, hi, or_false, hip, ↓reduceIte]

/-- The matrix with the ladder isolated and the entry `(p, q)` increased by `2 ^ k - 1`. -/
def ladderResult (M : Matrix ι ι R) (lv : ι → Option (ℕ × Bool)) (k : ℕ) (p q : ι) :
    Matrix ι ι R :=
  Matrix.of fun x y => if (lv x).isSome ∨ (lv y).isSome then (if x = y then 1 else 0)
    else if x = p ∧ y = q then M p q + ((2 : R) ^ k - 1) else M x y

omit [Fintype ι] in
theorem LadderSpec.finish (h : LadderSpec M lv k p q) :
    ladderStage M lv p (2 * k) (ladderRowA M lv p q k) = ladderResult M lv k p q := by
  ext x y
  have hg : ∀ z, ladderGone lv (2 * k) z ↔ (lv z).isSome := fun z => by
    rcases hz : lv z with _ | ⟨i, c⟩
    · simp [ladderGone_none hz]
    · rw [ladderGone_some hz]
      have := h.lt _ _ _ hz
      cases c <;> simp <;> omega
  simp only [ladderStage, ladderResult, Matrix.of_apply, hg]
  by_cases h1 : (lv x).isSome = true ∨ (lv y).isSome = true
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    push Not at h1
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h1
    by_cases hxp : x = p
    · rw [ite_eq_left hxp, hxp]
      by_cases hyq : y = q
      · rw [ite_eq_left ⟨rfl, hyq⟩]; simp [ladderRowA, hyq]
      · rw [ite_eq_right (fun e => hyq e.2)]
        simp [ladderRowA, hyq, h1.2]
    · rw [ite_eq_right hxp, ite_eq_right (fun e => hxp e.1)]

/-- **The ladder lemma.** -/
theorem pm_ladder (h : LadderSpec M lv k p q) : pm M = pm (ladderResult M lv k p q) := by
  have key : ∀ j, j ≤ k → pm M = pm (ladderStage M lv p (2 * j) (ladderRowA M lv p q j)) := by
    intro j
    induction j with
    | zero => intro _; rw [mul_zero, ← h.start]
    | succ j ih =>
      intro hj
      rw [ih (by omega), h.stepA j (by omega), h.stepB j (by omega)]
  rw [key k le_rfl, h.finish]

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
