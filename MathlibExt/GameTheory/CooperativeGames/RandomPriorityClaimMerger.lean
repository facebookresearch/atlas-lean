/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Merger effects under random-priority repayment -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RandomPriorityClaimMerger

/-- **Payment of an outsider in a creditor queue.** With estate $E$, the outsider has
claim $c$, and creditors before it have total claims $z$. Claims are paid in order until
the estate runs out. The outsider receives $\min(c,\max(0,E-z))$. The estate and all claims
are nonnegative; unused priority positions after exhaustion carry no payment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, sets out a bankruptcy
problem. The priority-queue award used here is defined here. -/
def outsider (E c z : ℝ) := min c (max 0 (E - z))

/-- **When splitting versus merging raises random-priority receipts.** A bloc holds two
claims $a,b$ against one outsider $c$. The estate $E$ lies between zero and the total
$T=a+b+c$. Compare the bloc's expected total award under the six equally likely orders
of three claims to its expected award under the two equally likely orders after merging.
Writing $f(z)=\min(c,\max(0,E-z))$, the separate-minus-merged advantage is
$[f(0)-f(a)-f(b)+f(a+b)]/6$. It is nonnegative for $2E≤T$, nonpositive for $2E≥T$, and
reverses sign exactly when $E$ is replaced by $T-E$ (that is, the advantage is negated).
Either inequality can be an equality away from the midpoint. Zero claims are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, specifies claims and
available assets. The random-order merger comparison is proved here. -/
theorem compare (a b c E : ℝ) (aa : 0 ≤ a) (bb : 0 ≤ b) (cc : 0 ≤ c) (ee : 0 ≤ E)
    (fit : E ≤ a + b + c) :
    let T := a + b + c
    let separate := fun x =>
      x - (2 * outsider x c 0 + outsider x c a + outsider x c b + 2 * outsider x c (a + b)) / 6
    let merged := fun x => x - (outsider x c 0 + outsider x c (a + b)) / 2
    let D := fun x => separate x - merged x
    D E=(outsider E c 0 - outsider E c a - outsider E c b + outsider E c (a + b)) / 6 ∧
      D (T - E)= -D E ∧ (2 * E ≤ T → 0 ≤ D E) ∧ (T ≤ 2 * E → D E ≤ 0) ∧
      separate E ∈ Set.Icc (0 : ℝ) E ∧ merged E ∈ Set.Icc (0 : ℝ) E ∧ merged E ≤ a + b := by
  intro T separate merged D
  have expr x : D x=
      (outsider x c 0 - outsider x c a - outsider x c b + outsider x c (a + b)) / 6 := by
    dsimp [D, separate, merged]; ring
  have refl (z : ℝ) : outsider E c z + outsider (T - E) c (a + b - z)=c := by
    dsimp [outsider, T]; simp only [min_def, max_def]; split_ifs <;> linarith
  have mirror : D (T - E)= -D E := by
    rw [expr, expr]
    have h₁ := refl 0; have h₂ := refl a; have h₃ := refl b; have h₄ := refl (a + b)
    simp only [sub_zero, add_sub_cancel_left, add_sub_cancel_right, sub_self] at h₁ h₂ h₃ h₄
    linarith
  have sign x (low : 2 * x ≤ T) : 0 ≤ D x := by
    rw [expr]; dsimp only [outsider, T] at low ⊢
    simp only [min_def, max_def]; split_ifs <;> linarith
  have bounds z (nz : 0 ≤ z) : outsider E c z ∈ Set.Icc (0 : ℝ) E :=
    ⟨le_min cc (le_max_left ..), (min_le_right ..).trans (max_le ee (by linarith))⟩
  have ⟨a₁, b₁⟩ := bounds 0 le_rfl; have ⟨a₂, b₂⟩ := bounds a aa
  have ⟨a₃, b₃⟩ := bounds b bb; have ⟨a₄, b₄⟩ := bounds (a + b) (add_nonneg aa bb)
  refine ⟨expr E, mirror, sign E, ?_, ?_, ?_, ?_⟩
  · intro hi; have h := sign (T - E) (by linarith); linarith
  · dsimp [separate]; constructor <;> linarith
  · dsimp [merged]; constructor <;> linarith
  · have h : E - (a + b) ≤ outsider E c (a + b) := le_min (by linarith only [fit]) (le_max_right ..)
    have z : outsider E c (a + b) ≤ outsider E c 0 := by
      dsimp [outsider]; apply min_le_min_left; apply max_le_max_left; linarith
    dsimp [merged]; linarith

end MathlibExt.GameTheory.RandomPriorityClaimMerger
