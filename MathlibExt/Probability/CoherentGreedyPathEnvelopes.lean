/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Coherent perturbations along a conditional-expectation path

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, greedy conditional expectations, p. 59. Vadhan chooses the branch with larger conditional
mean. The inverse problem with coherent interval-valued payoffs is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CoherentGreedyPathEnvelopes

/-- **A root mean attainable while following a specified greedy path.** At the leaf
the payoff lies in its supplied interval. At each binary fork the sibling mean may be
chosen in its own interval, but it cannot exceed the chosen child's mean. The parent
mean is exactly the average of the two; one cannot perturb its displayed score again.
The list starts at the root. Equality permits the target child to win a tie.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, greedy conditional expectations, p. 59. Vadhan follows a branch with large conditional
expectation. The coherent interval constraints are defined here. -/
def follows (leaf : ℝ × ℝ) : List (ℝ × ℝ) → ℝ → Prop
  | [], z => leaf.1 ≤ z ∧ z ≤ leaf.2
  | h::s, z => ∃ x y, follows leaf s x ∧ h.1 ≤ y ∧ y ≤ h.2 ∧ y ≤ x ∧ 2*z=x+y

/-- **Interval of root scores predicted by backward propagation.** An empty option
marks an inconsistent leaf interval, sibling interval, or branch choice. The two
numbers of a returned interval are its inclusive endpoints.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, greedy conditional expectations, p. 59. Vadhan averages the two conditional branch scores.
The interval calculation for steering a prescribed path is derived here. -/
noncomputable def bounds (leaf : ℝ × ℝ) : List (ℝ × ℝ) → Option (ℝ × ℝ)
  | [] => if leaf.1 ≤ leaf.2 then some leaf else none
  | h::s => do
    let (l,u) ← bounds leaf s
    if h.1 ≤ h.2 ∧ h.1 ≤ u then
      some ((max l h.1+h.1)/2,(u+min h.2 u)/2)
    else none

/-- **Coherent greedy perturbations attain the entire computed interval.** For any
real leaf bounds and list of real sibling bounds, the recursion fails exactly when no
root score supports the prescribed choices. On success its endpoints are ordered and
every intervening score, including both endpoints, has a coherent realization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, greedy conditional expectations, p. 59. Vadhan uses conditional means to choose the next
bit. The exact steering region for possibly inconsistent real intervals is proved here. -/
theorem exactRange (leaf : ℝ × ℝ) (s : List (ℝ × ℝ)) :
    match bounds leaf s with
    | none => ∀ z, ¬follows leaf s z
    | some (l,u) => l ≤ u ∧ ∀ z, follows leaf s z ↔ l ≤ z ∧ z ≤ u := by
  induction s with
  | nil =>
    by_cases h : leaf.1 ≤ leaf.2
    · simp only [bounds,ite_eq_left h]; exact ⟨h,fun _ ↦ Iff.rfl⟩
    · simp only [bounds,ite_eq_right h]; intro z ⟨a,b⟩; exact h (a.trans b)
  | cons h s ih =>
    rcases h with ⟨a,b⟩; cases e : bounds leaf s with
    | none => simp only [e] at ih; simp [bounds,e,follows,ih]
    | some t =>
      obtain ⟨l,u⟩ := t; simp only [e] at ih; obtain ⟨lu,iff⟩ := ih
      by_cases ok : a ≤ b ∧ a ≤ u
      · have eqn : bounds leaf ((a,b)::s)=some ((max l a+a)/2,(u+min b u)/2) := by
          simp [bounds,e,ok]
        rw [eqn]
        obtain ⟨ab,au⟩ := ok
        have mu := max_le lu au; have am := le_min ab au
        constructor
        · linarith
        · intro z; simp only [follows,iff]; constructor
          · rintro ⟨x,y,⟨lx,xu⟩,ay,yb,yx,eq⟩
            have mx := max_le lx (ay.trans yx); have ym := le_min yb (yx.trans xu)
            constructor <;> linarith
          · rintro ⟨lo,hi⟩; let x := max l (max z (2*z-b))
            have la := le_max_left l a; have aa := le_max_right l a
            have mb := min_le_left b u; have mm := min_le_right b u
            have ux : x ≤ u := max_le lu (max_le (by linarith) (by linarith))
            have xl := le_max_left l (max z (2*z-b))
            have xl' := le_max_right l (max z (2*z-b))
            have zx : z ≤ x := (le_max_left ..).trans xl'
            have bx : 2*z-b ≤ x := (le_max_right ..).trans xl'
            have ax : x ≤ 2*z-a := max_le (by linarith) (max_le (by linarith) (by linarith))
            exact ⟨x,2*z-x,⟨xl,ux⟩,by linarith,by linarith,by linarith,by ring⟩
      · have eqn : bounds leaf ((a,b)::s)=none := by simp [bounds,e,ok]
        rw [eqn]; intro z; rintro ⟨x,y,h,ay,yb,yx,_⟩; obtain ⟨_,xu⟩ := (iff x).mp h
        exact ok ⟨ay.trans yb,(ay.trans yx).trans xu⟩

end MathlibExt.Probability.CoherentGreedyPathEnvelopes
