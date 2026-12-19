/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Incentive costs of restricting a Groves allocation range -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.GrovesRangeRegret

/-- **Realized utility for a fixed true valuation.** Hold the reports of all other bidders
fixed. At a report $r$, an allocation rule chooses $f(r)$, the sum of the other reported
values there is $s(f(r))$, and the price is $h-s(f(r))+u(r)$. Here $h$ is a report-independent
offset and $u$ is a possible pricing error. Utility uses the bidder's true value $v$, not
its reported value. Money is transferable and all quantities are real.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Figure 16.2, p. 290, and Theorem 16.2.6, p. 292,
give the Groves offset convention and truthfulness for welfare maximization. The allocation
rule and error term in this definition need not satisfy the exact theorem's hypotheses. -/
def utility {R A : Type*} (v s : A → ℝ) (f : R → A) (h : ℝ) (u : R → ℝ) (r : R) :=
  v (f r) - (h - s (f r) + u r)

/-- **Exact regret on the attainable outcome range.** Fix a nonempty finite set of reports
including the truthful report $r_0$. With any allocation rule and a common offset, the
maximum improvement in true utility is exactly the highest true-plus-other-reports welfare
on the attained range minus welfare at $r_0$. The bound is attained by a report in the
allowed set. Changing the offset has no effect, even if the rule misses a better unattained
outcome. Thus a truthful report is an additive best reply exactly at tolerances at least
this welfare gap.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 16.2.6 and proof, p. 292, establish
truthfulness for welfare maximization. The converse on the attained range and the exact
approximation tolerance for an arbitrary rule are proved here. -/
theorem range_gap {R A : Type*} (S : Finset R) (v s : A → ℝ) (f : R → A) (h : ℝ) (r₀ : R)
    (mem : r₀ ∈ S) : let W := fun r => v (f r) + s (f r)
    ∃ r ∈ S, IsGreatest (W '' (S : Set R)) (W r) ∧
      IsGreatest ((fun q => utility v s f h (fun _ => 0) q - utility v s f h (fun _ => 0) r₀) ''
        (S : Set R)) (W r - W r₀) ∧ ∀ ε : ℝ,
        ((∀ q ∈ S, utility v s f h (fun _ => 0) q ≤ utility v s f h (fun _ => 0) r₀ + ε) ↔
          W r - W r₀ ≤ ε) := by
  intro W; obtain ⟨r, hr, best⟩ := Finset.exists_max_image S W ⟨r₀, mem⟩
  have eq (q : R) : utility v s f h (fun _ => 0) q = W q - h := by dsimp [utility, W]; ring
  refine ⟨r, hr,⟨⟨r, hr, rfl⟩, ?_⟩,⟨⟨r, hr, by simp only [eq]; ring⟩, ?_⟩, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact best q hq
  · rintro _ ⟨q, hq, rfl⟩; simp only [eq]; linarith [best q hq]
  · intro ε; simp only [eq]; constructor
    · intro le; linarith [le r hr]
    · intro le q hq; linarith [best q hq]

/-- **Effect of imperfect prices.** For a fixed true valuation, suppose every reachable
report's welfare is at most $g$ above the truthful outcome. If the pricing error between
the truthful report and any other allowed report falls by at most $d$, no utility gain can
exceed $g+d$. Conversely, if all utility gains are at most $e$ and price errors can rise by
at most $d$, the reachable welfare gap is at most $e+d$. No absolute bound on offsets enters.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 16.2.6 and proof, p. 292, compare truthful
utility with total surplus. The signed bounds for report-dependent errors are proved here. -/
theorem oscillation {R A : Type*} (S : Set R) (v s : A → ℝ) (f : R → A) (h : ℝ) (u : R → ℝ)
    (t : R) (g d : ℝ) : let W := fun q => v (f q) + s (f q); let U := utility v s f h u
    ((∀ q ∈ S, W q - W t ≤ g) → (∀ q ∈ S, u t - u q ≤ d) → ∀ q ∈ S, U q - U t ≤ g + d) ∧
    ((∀ q ∈ S, U q - U t ≤ g) → (∀ q ∈ S, u q - u t ≤ d) → ∀ q ∈ S, W q - W t ≤ g + d) := by
  intro W U; have eq (q) : U q - U t = W q - W t + (u t - u q) := by dsimp [utility, U, W]; ring
  constructor <;> intro a b q hq <;> linarith [eq q, a q hq, b q hq]

/-- **Both additive terms are necessary.** For arbitrary nonnegative $g,d$, two reports and
two outcomes suffice to realize a welfare gain $g$ and a simultaneous utility gain $g+d$:
the pricing error falls by $d$ on switching from the designated truthful report. This witnesses
sharpness of the uniform certificate, not a claim that exact VCG has positive regret.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 16.2.6, p. 292, concerns exact truthfulness.
The sharp two-report example with approximate outcomes and prices is constructed here. -/
theorem tight (g d : ℝ) (hg : 0 ≤ g) (hd : 0 ≤ d) :
    ∃ (v u : Bool → ℝ), (∀ r, v r - v false ≤ g ∧ u false - u r ≤ d) ∧
      utility v (fun _ => 0) id 0 u true - utility v (fun _ => 0) id 0 u false=g + d := by
  refine ⟨fun r => if r then g else 0, fun r => if r then 0 else d, ?_, ?_⟩
  · intro r; cases r <;> simp [hg, hd]
  · simp [utility]

end MathlibExt.GameTheory.GrovesRangeRegret
