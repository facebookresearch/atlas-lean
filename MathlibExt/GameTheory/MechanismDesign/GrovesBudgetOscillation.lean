/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Budget corrections by report-independent offsets -/

@[expose] public section
namespace MathlibExt.GameTheory.GrovesBudgetOscillation

/-- **Residual receipts after separable adjustments.** Two agents submit reports $i$ and
$b$, with $b$ binary. Let $R(i,b)$ be total receipts net of a target budget. An adjustment
$u_i$ paid to the second agent cannot depend on its own report; an adjustment $v_b$ paid
to the first cannot depend on its own report. Net receipts after both adjustments are
$R(i,b)-u_i-v_b$. Offsets may be positive or negative; individual rationality is not imposed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Figure 16.2, p. 290, permits a report-independent
offset; Theorem 16.2.6, p. 292, proves truthfulness for VCG. This budget fit is local. -/
def residual {I : Type*} (R : I → Bool → ℝ) (u : I → ℝ) (v : Bool → ℝ) (i : I) (b : Bool) :=
  R i b - u i - v b

/-- **Best two-sided budget correction.** For each first report let $d_i$ be the difference
between receipts at the second agent's two reports. Suppose the smallest and largest such
differences are attained at $l$ and $h$. The least possible maximum absolute residual over
all report pairs is $(d_h-d_l)/4$. Thus exact budget balance is possible precisely when all
row differences are equal. The attainability construction centers the two receipts in each
row and uses the midpoint of the extreme differences as the between-column adjustment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Figure 16.2, p. 290, describes offsets independent
of the bidder's report. The sharp uniform budget approximation over two columns is proved here. -/
theorem uniform {I : Type*} (R : I → Bool → ℝ) (lo hi : I) :
    let d := fun i => R i true - R i false
    (∀ i, d i ∈ Set.Icc (d lo) (d hi)) → ∀ e : ℝ,
      (∃ u v, ∀ i b, |residual R u v i b| ≤ e) ↔ (d hi - d lo) / 4 ≤ e := by
  intro d box e; constructor
  · rintro ⟨u, v, bound⟩
    have h₁ := (abs_le.mp (bound hi true)).2; have h₂ := (abs_le.mp (bound hi false)).1
    have l₁ := (abs_le.mp (bound lo true)).1; have l₂ := (abs_le.mp (bound lo false)).2
    dsimp [residual, d] at *; linarith
  · intro eok
    let mid := (d hi + d lo) / 2
    let u := fun i => (R i true + R i false) / 2
    let v := fun b : Bool => if b then mid / 2 else -mid / 2
    refine ⟨u, v, ?_⟩; intro i b; obtain ⟨L, H⟩ := box i
    cases b <;> apply abs_le.mpr <;> dsimp [residual, u, v, mid, d] at * <;>
      constructor <;> linarith

/-- **Least no-deficit surplus cap.** On the same report domain suppose corrected receipts
must always be nonnegative and at most $k$. This is possible precisely when $k$ is at least
half the spread of row differences. The no-deficit optimum is therefore twice the optimum
for absolute imbalance. Both directions use a single common offset of $k/2$; such a change
is independent of both reports and does not affect any payment incentive comparison.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Figure 16.2, p. 290, and Theorem 16.2.6, p. 292,
provide the offset and truthfulness setting. The one-sided optimum is proved here. -/
theorem no_deficit {I : Type*} (R : I → Bool → ℝ) (lo hi : I) (k : ℝ) :
    let d := fun i => R i true - R i false
    (∀ i, d i ∈ Set.Icc (d lo) (d hi)) →
      ((∃ u v, ∀ i b, residual R u v i b ∈ Set.Icc 0 k) ↔ (d hi - d lo) / 2 ≤ k) := by
  intro d box; constructor
  · rintro ⟨u, v, ok⟩
    have h := (uniform R lo hi box (k / 2)).1 (by
      refine ⟨fun i => u i + k / 2, v, ?_⟩; intro i b; apply abs_le.mpr
      obtain ⟨l, h⟩ := ok i b; dsimp [residual] at *; constructor <;> linarith)
    change (d hi - d lo) / 4 ≤ k / 2 at h; linarith
  · intro cap; have bound : (d hi - d lo) / 4 ≤ k / 2 := by linarith
    obtain ⟨u, v, h⟩ := (uniform R lo hi box (k / 2)).2 bound
    refine ⟨fun i => u i - k / 2, v, ?_⟩; intro i b; obtain ⟨l, h⟩ := abs_le.mp (h i b)
    dsimp [residual] at *; constructor <;> linarith

end MathlibExt.GameTheory.GrovesBudgetOscillation
