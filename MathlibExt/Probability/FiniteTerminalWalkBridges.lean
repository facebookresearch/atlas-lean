/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.MarkovChain.InhomogeneousForwardBackward
import Mathlib.Tactic

/-!
# Conditioned transitions along a finite walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row transition matrices, pp. 35–36. Vadhan describes one-step row
evolution and a hitting-time quantile. The terminal reweighting, finite bridge and treatment of
null histories are derived here.

Probability reading (not stated by the declarations below, which allow arbitrary real
weights): when every row of `P` is a probability row, `g` is the indicator of a terminal event
and the initial backward value `back P g n i` is positive, `back P g n i` is the chance of
ending in the event after `n` steps from `i` (not of ever hitting it), and dividing the
identity of `path` by it gives the conditional law of the path given the terminal event.
-/

@[expose] public section
namespace MathlibExt.Probability.FiniteTerminalWalkBridges
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Backward terminal value.** For a finite table of real weights $P$ and real terminal
rewards $g$, `back P g 0 = g` and `back P g (n + 1) i` is the weighted sum
$\sum_j P(i, j)\, \mathrm{back}(n)(j)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row transition matrices, pp. 35–36. The book advances a law one step.
This dual evolution is used here for finite terminal conditioning. -/
noncomputable def back (P : I → I → ℝ) (g : I → ℝ) : ℕ → I → ℝ
  | 0 => g
  | n+1 => fun i ↦ ∑ j, P i j * back P g n j

/-- **Finite-horizon conditioned transition.** With $n$ further steps after this move,
`bridge P g n i j` is the ratio $P(i, j)\, \mathrm{back}(n)(j) / \mathrm{back}(n+1)(i)$ when the
denominator is nonzero; when it is zero, it is $1$ if $j = i$ and $0$ otherwise (a self-loop).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row transition matrices, pp. 35–36. Vadhan gives ordinary graph
transition probabilities. This reward tilt and null-row convention are defined here. -/
noncomputable def bridge (P : I → I → ℝ) (g : I → ℝ) (n : ℕ) (i j : I) :=
  if back P g (n+1) i = 0 then (if i=j then 1 else 0)
  else P i j * back P g n j / back P g (n+1) i

omit [DecidableEq I] in
private lemma nonnegBack (P : I → I → ℝ) (g : I → ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (hg : ∀ i, 0 ≤ g i) (n : ℕ) (i : I) : 0 ≤ back P g n i := by
  induction n generalizing i with
  | zero => exact hg i
  | succ n ih => exact sum_nonneg fun j _ ↦ mul_nonneg (hp i j) (ih j)

/-- **A stochastic row with a cross-multiplied bridge identity.** For a nonnegative table
and nonnegative rewards on finitely many states, every tilted row is a probability row,
including when its backward mass is zero. The old edge weight times the destination value
always equals the tilted edge weight times the starting value; no division by zero is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row transition matrices, pp. 35–36. The stochastic row and identity
for a terminally conditioned walk are proved here, not in the cited graph hitting-time result. -/
theorem row (P : I → I → ℝ) (g : I → ℝ) (hp : ∀ i j, 0 ≤ P i j) (hg : ∀ i, 0 ≤ g i)
    (n : ℕ) (i : I) :
    (∀ j, 0 ≤ bridge P g n i j) ∧ (∑ j, bridge P g n i j) = 1 ∧ ∀ j,
      back P g (n+1) i * bridge P g n i j = P i j * back P g n j := by
  by_cases h : back P g (n+1) i = 0
  · have none := (sum_eq_zero_iff_of_nonneg (fun j _ ↦
      mul_nonneg (hp i j) (nonnegBack P g hp hg n j))).mp h
    refine ⟨fun j ↦ by simp only [bridge,h,ite_true]; split_ifs <;> norm_num,
      by simp [bridge,h],fun j ↦ ?_⟩
    rw [h,zero_mul,none j (mem_univ _)]
  · refine ⟨fun j ↦ ?_,?_,fun j ↦ ?_⟩
    · simp only [bridge,h,ite_false]
      exact div_nonneg (mul_nonneg (hp i j) (nonnegBack P g hp hg n j))
        (nonnegBack P g hp hg (n+1) i)
    · simp only [bridge,h,ite_false,← sum_div]; exact div_self h
    · simp only [bridge,h,ite_false]; field_simp

/-- **Weight of a complete path.** Given a transition rule indexed by the number of steps
remaining after the current one, multiply its entries along the listed successive states.
The empty list stays at its starting state and has weight one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row transition matrices, pp. 35–36. The source supplies one-step
graph evolution. The horizon-dependent path product is local. -/
noncomputable def pathMass (Q : ℕ → I → I → ℝ) (i : I) : List I → ℝ
  | [] => 1
  | j::L => Q L.length i j * pathMass Q j L

omit [DecidableEq I] in
/-- **The backward value is the constant-step backward vector.** For a finite table of real
weights $P$, real terminal rewards $g$ and all $n, t \in \mathbb{N}$, `back P g n` equals
`backwardVec (fun _ ↦ P) g n t`, the backward vector for $n$ steps started at step $t$ with the
same weights $P$ at every step.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, row transition matrices, pp. 35–36. The identification with `backwardVec` is proved
here. -/
theorem back_eq_backwardVec (P : I → I → ℝ) (g : I → ℝ) (n t : ℕ) :
    back P g n = InhomogeneousPathSums.backwardVec (fun _ ↦ P) g n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    funext i
    simp only [back, InhomogeneousPathSums.backwardVec, ih (t + 1)]

/-- **Conditioning formula for every path.** For a nonnegative finite table $P$, nonnegative
terminal rewards $g$, a start state $i$ and a list $L$ of successive states, `back P g |L| i`
times the `bridge` mass of the path equals its `P` mass times $g$ at the last state of the path
(at $i$ when $L$ is empty). For the empty path both sides equal $g(i)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row transition matrices, pp. 35–36. The book defines hitting via
visits up to a horizon. The conditioning event here is at the terminal instant only; this path
identity is derived here. -/
theorem path (P : I → I → ℝ) (g : I → ℝ) (hp : ∀ i j, 0 ≤ P i j) (hg : ∀ i, 0 ≤ g i)
    (i : I) (L : List I) :
    back P g L.length i * pathMass (bridge P g) i L =
      pathMass (fun _ ↦ P) i L * g (L.getLastD i) := by
  induction L generalizing i with
  | nil => simp [back,pathMass]
  | cons j L ih =>
    simp only [List.length_cons,pathMass,List.getLastD_cons]
    rw [← mul_assoc,(row P g hp hg _ i).2.2,
      mul_assoc,ih,← mul_assoc]

end MathlibExt.Probability.FiniteTerminalWalkBridges
