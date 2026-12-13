/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A random ceiling on a self-assessed property charge -/

@[expose] public section
namespace MathlibExt.GameTheory.CappedTaxCompulsorySale
open Finset

/-- **Owner's receipt from a declaration subject to sale and a capped charge.** The
owner reports a nonnegative integer $x$. In a public state the outside use value is
$b$ and the tax ceiling is $c$, also nonnegative integers. If $b>x$ a sale at $x$ is
compulsory; otherwise the owner keeps the asset with own use value $v$. In either
case the charge is the smaller of $x$ and $c$. Receipts are net of this charge.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
payoffs. The mandatory sale and capped charge are specified here. -/
def receipt (v : ℝ) (x b c : ℕ) : ℝ := (if b≤x then v else (x : ℝ)) - (min x c : ℕ)

/-- **Efficient compulsory-sale choices require the tax cap to mirror the outside-value law.**
Fix a finite state space with nonnegative probabilities summing to one. The outside
value and the cap may depend on each other but not on the declaration. For every
nonnegative integer owner value require every report that maximizes expected use
value to maximize the owner's expected net receipt, including ties. This holds if
and only if the cap and the outside value have identical upper-tail probabilities
at every integer threshold. Then the owner's objective and the physical objective
differ by a report-independent constant, so their complete maximizing sets agree.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the unilateral
payoff comparison. The identification of the whole cap law is derived here. -/
theorem implement {I : Type*} [Fintype I] (p : I → ℝ) (b c : I → ℕ)
    (nn : ∀ i, 0 ≤ p i) (mass : (∑ i, p i) = 1) :
    let avg := fun f : I → ℝ => ∑ i, p i * f i
    let social := fun (v x : ℕ) => avg (fun i => if b i≤x then (v : ℝ) else (b i : ℝ))
    let own := fun (v x : ℕ) => avg (fun i => receipt v x (b i) (c i))
    let tail := fun (z : I → ℕ) (k : ℕ) => avg (fun i => if k<z i then 1 else 0)
    let opt := fun (f : ℕ → ℝ) k => ∀ j, f j≤f k
    ((∀ v x, opt (social v) x → opt (own v) x) ↔ ∀ k, tail c k=tail b k) ∧
      ((∀ k, tail c k=tail b k) → ∀ v x, own v x=social v x - avg (fun i => (b i : ℝ))) ∧
      tail c 0≤1 := by
  classical
  intro avg social own tail opt
  let fees := fun (z : I → ℕ) (x : ℕ) => avg (fun i => (min x (z i) : ℕ))
  have step (z : I → ℕ) k : fees z (k + 1)=fees z k + tail z k := by
    dsimp [fees, tail, avg]; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    by_cases h : k<z i
    · rw [min_eq_left (by omega : k + 1≤z i), min_eq_left h.le, ite_eq_left h]; push_cast; ring
    · have l : z i≤k := by omega
      rw [min_eq_right (by omega : z i≤k + 1), min_eq_right l, ite_eq_right h]; ring
  have ident v x : own v x=social v x - avg (fun i => (b i : ℝ)) + fees b x - fees c x := by
    dsimp [own, social, avg, fees, receipt]
    rw [← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro i _; by_cases h : b i≤x
    · simp only [h,↓reduceIte, min_eq_right h]; ring
    · simp only [h,↓reduceIte, min_eq_left (le_of_not_ge h)]; ring
  have reduce (ht : ∀ k, tail c k=tail b k) v x :
      own v x=social v x - avg (fun i => (b i : ℝ)) := by
    have eq k : fees c k=fees b k := by
      induction k with
      | zero => simp [fees, min_def]
      | succ k ih => rw [step, step, ih, ht]
    rw [ident, eq]; ring
  refine ⟨⟨?_, ?_⟩, reduce, ?_⟩
  · intro truthful k
    have efficient j (near : j=k ∨ j=k + 1) : opt (social (k + 1)) j := by
      intro r; dsimp [social, avg]; apply sum_le_sum; intro i _
      apply mul_le_mul_of_nonneg_left _ (nn i)
      rcases near with e|e <;> rw [e] <;> split_ifs <;> exact_mod_cast (by omega)
    have l := efficient k (Or.inl rfl); have r := efficient (k + 1) (Or.inr rfl)
    have se := le_antisymm (r k) (l (k + 1))
    have pe := le_antisymm (truthful _ _ r k) (truthful _ _ l (k + 1))
    rw [ident, ident, se, step, step] at pe; linarith only [pe]
  · intro ht v x hx j; rw [reduce ht, reduce ht]; exact sub_le_sub_right (hx j) _
  · rw [← mass]; dsimp [tail, avg]; apply sum_le_sum; intro i _
    split_ifs <;> nlinarith only [nn i]

end MathlibExt.GameTheory.CappedTaxCompulsorySale
