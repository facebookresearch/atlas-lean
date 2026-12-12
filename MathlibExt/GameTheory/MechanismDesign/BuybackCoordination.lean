/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Demand-uniform coordination by a buyback contract -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BuybackCoordination

/-- **Returned inventory credited at a buyback price.** A retailer orders $q$ units in
advance at wholesale price $w$ each, sells as many as demand $d$ permits at price $p$,
and receives $b$ for each unsold unit. Physical salvage is zero. Thus an integrated firm
with unit production cost $c$ earns $p\min(q,d)-cq$. Quantities and demand are integers;
prices and profits can be real.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, concerns advance purchases
with unsold stock. The retailer's buyback receipts are defined here. -/
def store (p w b : ℝ) (q d : ℕ) := p * (min q d : ℕ) + b * ((q - min q d : ℕ) : ℝ) - w * q

/-- **The unique wholesale term that coordinates all demand laws.** Let selling price
exceed positive unit cost and let the credit for returns be nonnegative and below the
selling price. For a given credit $b$, every finite demand law and integer order cap give
the retailer and integrated firm exactly the same maximizing orders, ties included, if
and only if $w=b+(p-b)c/p$. At this price the retailer receives fraction $(p-b)/p$ of
integrated profit for every realized demand and order; the rest accrues to the supplier.
For necessity one unit of capacity suffices: no-sale versus one-sale demand with sale
probability $c/p$ makes the two integrated orders tie. The result allows zero buyback credit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, models inventory exposed
to uncertain sales. The characterization for buyback contracts is proved here. -/
theorem coordinate (p c w b : ℝ) (cost : 0 < c) (margin : c < p) (credit : b ∈ Set.Ico 0 p) :
    let firm := fun (q d : ℕ) => p * (min q d : ℕ) - c * q
    let mean := fun (L : List (ℝ × ℕ)) (v : ℕ → ℕ → ℝ) q => (L.map (fun u => u.1 * v q u.2)).sum
    let law := fun L : List (ℝ × ℕ) => (∀ u ∈ L, 0 ≤ u.1) ∧ (L.map Prod.fst).sum=1
    let best := fun (v : ℕ → ℝ) (n q : ℕ) => q ≤ n ∧ ∀ k ≤ n, v k ≤ v q
    let test := [(1 - c / p, 0), (c / p, 1)]
    let terms := w=b + (p - b) * c / p
    ((∀ L, law L → ∀ n q, best (mean L firm) n q ↔ best (mean L (store p w b)) n q) ↔ terms) ∧
      ((best (mean test (store p w b)) 1 0 ∧ best (mean test (store p w b)) 1 1) ↔ terms) ∧
      (terms → ∀ q d, store p w b q d=((p - b) / p) * firm q d) := by
  intro firm mean law best test terms
  have pp := cost.trans margin
  have rho : 0 < (p - b) / p := div_pos (sub_pos.mpr credit.2) pp
  have state (ok : terms) q d : store p w b q d=((p - b) / p) * firm q d := by
    dsimp [terms] at ok; dsimp [store, firm]; rw [Nat.cast_sub (min_le_left ..), ok]
    field_simp; ring
  have scale (ok : terms) (L : List (ℝ × ℕ)) q :
      mean L (store p w b) q=((p - b) / p) * mean L firm q := by
    induction L with
    | nil => simp [mean]
    | cons u L ih =>
      dsimp [mean] at ih ⊢; simp only [List.map_cons, List.sum_cons]; rw [state ok, ih]; ring
  have allBest (ok : terms) L n q : best (mean L firm) n q ↔ best (mean L (store p w b)) n q := by
    dsimp [best]; simp_rw [scale ok]; simp only [mul_le_mul_iff_right₀ rho]
  have valid : law test := by
    dsimp [law, test]; constructor
    · intro u mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl|rfl
      · exact sub_nonneg.mpr ((div_le_one pp).2 margin.le)
      · exact (div_pos cost pp).le
    · simp
  have zero (q : ℕ) (hq : q ≤ 1) : mean test firm q=0 := by
    interval_cases q <;> dsimp [test, mean, firm] <;> norm_num; field_simp; ring
  have tie q (hq : q ≤ 1) : best (mean test firm) 1 q :=
    ⟨hq, fun k h => by rw [zero q hq, zero k h]⟩
  have forces (ok : best (mean test (store p w b)) 1 0 ∧ best (mean test (store p w b)) 1 1) :
      terms := by
    have eq := le_antisymm (ok.1.2 1 le_rfl) (ok.2.2 0 (by decide)); dsimp [terms]
    dsimp [mean, test, store] at eq; norm_num at eq; field_simp at eq ⊢; linarith only [eq]
  exact ⟨⟨fun h => forces ⟨(h test valid 1 0).1 (tie 0 (by decide)),
      (h test valid 1 1).1 (tie 1 le_rfl)⟩,
    fun ok L _ => allBest ok L⟩,⟨forces, fun ok => ⟨(allBest ok test 1 0).1 (tie _ (by decide)),
      (allBest ok test 1 1).1 (tie _ le_rfl)⟩⟩, state⟩

end MathlibExt.GameTheory.BuybackCoordination
