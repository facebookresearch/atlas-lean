/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Mixed-parent reports with few switches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163. Vadhan asks about recovery when a reply can come from either
secret at each question. This counting problem restricts switches along an ordered transcript for
a fixed pair of parents; it does not solve the unrestricted recovery problem.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.LimitedSwitchParentReports
open Finset

/-- **Parent choice after a set of switches.** Start from a supplied bit and toggle
it at each selected boundary before the current visible position. Boundaries are indexed
by the earlier of their two visible positions. Only the order of disagreements matters;
a switch in an intervening stretch of identical symbols can be moved to its boundary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163. Vadhan's exercise allows either parent's answer. This model
permits only a bounded number of changes of parent on the distinguishable positions. -/
def choice (b : Bool) (T : Finset ℕ) : ℕ → Bool
  | 0 => b
  | i+1 => if i ∈ T then !(choice b T i) else choice b T i

/-- **A report with constant choices between visible switch boundaries.** The listed
coordinates are precisely the disagreements, in their original order. Coordinates on
which both parents agree can be reinserted verbatim and create no additional observations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163. The textbook models questions for two fixed secrets. The switch
restriction here refers to an ordered family of questions, not to an error budget in Hamming
distance. -/
def report {A : Type*} {d : ℕ} (x y : Fin d → A) (b : Bool) (T : Finset ℕ) (i : Fin d) :=
  if choice b T i.val then x i else y i

/-- **Exact count at a switch budget.** For two parents disagreeing at $n+1$ ordered
coordinates, all distinct reports with at most $k$ visible switches are counted by twice
the sum of $\binom{n}{j}$ for $0\le j\le k$. A report determines both its initial choice
and every switch boundary; conversely those data generate the report. If there are no
disagreement coordinates, all parameter choices produce the unique empty report. No
alphabet cardinality assumption is needed, only decidable comparison for finite images.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163. Problem 5.7 asks for query designs for freely mixed parents. Here
the question sequence and parent pair are given and the count separates visible switches from
redundant switches at equal symbols. -/
theorem count {A : Type*} [DecidableEq A] (n k : ℕ) (x y : Fin (n + 1) → A)
    (diff : ∀ i, x i ≠ y i) :
    let F := (range n).powerset.filter (fun T ↦ T.card ≤ k)
    let P := (univ : Finset Bool) ×ˢ F
    let emit := fun p : Bool × Finset ℕ ↦ report x y p.1 p.2
    Set.InjOn emit (↑P) ∧ (P.image emit).card=2*∑ j ∈ range (k+1),n.choose j ∧
      ∀ u v : Fin 0 → A,∀ b c T U,report u v b T=report u v c U := by
  classical
  intro F P emit
  have inj : Set.InjOn emit (↑P) := by
    rintro ⟨b,T⟩ m ⟨c,U⟩ h eq
    have same i (hi : i ≤ n) : choice b T i=choice c U i := by
      let j : Fin (n+1) := ⟨i,by omega⟩; have q := congrFun eq j
      change report x y b T j=report x y c U j at q
      unfold report at q
      change (if choice b T i then _ else _)=(if choice c U i then _ else _) at q
      cases l : choice b T i <;> cases r : choice c U i <;> simp_all [Ne.symm (diff j)]
    have bc := same 0 (by omega); change b=c at bc; apply Prod.ext bc; ext i
    by_cases lt : i<n
    · have a := same i lt.le; have e := same (i+1) lt
      simp only [choice,a] at e; by_cases l : i ∈ T <;> by_cases r : i ∈ U <;> simp_all
    · have ltT := mem_powerset.mp (mem_filter.mp (mem_product.mp m).2).1
      have ltU := mem_powerset.mp (mem_filter.mp (mem_product.mp h).2).1
      exact ⟨fun t ↦ (lt (mem_range.mp (ltT t))).elim,fun u ↦ (lt (mem_range.mp (ltU u))).elim⟩
  have layer j (hj : j ∈ range (k+1)) : F.filter (fun S ↦ S.card=j)=(range n).powersetCard j := by
    ext S; simp [F,mem_powersetCard]; have := mem_range.mp hj; omega
  have total := sum_card_fiberwise_eq_card_filter F (range (k+1)) Finset.card
  have filt : F.filter (fun S ↦ S.card ∈ range (k+1))=F := by
    apply filter_true_of_mem; intro S h; exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  rw [filt] at total; have sz : F.card=∑ j ∈ range (k+1),n.choose j := by
    rw [← total]; apply sum_congr rfl; intro j hj; rw [layer j hj,card_powersetCard,card_range]
  exact ⟨inj,by rw [card_image_of_injOn inj,card_product,card_univ,Fintype.card_bool,sz],
    fun u v b c T U ↦ funext (fun i ↦ Fin.elim0 i)⟩

end MathlibExt.InformationTheory.LimitedSwitchParentReports
