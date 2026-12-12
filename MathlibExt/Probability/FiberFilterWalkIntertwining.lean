/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Fiber laws under observation of a coarse walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan evolves finite walk
distributions. The fiber-supported lifting criterion and unnormalized filtering identity here
concern a supplied initial family, not strong lumpability for arbitrary initial states.
-/

@[expose] public section
namespace MathlibExt.Probability.FiberFilterWalkIntertwining
open Finset
variable {I B : Type*} [Fintype I] [DecidableEq B]

/-- **Filter one observation.** Advance the hidden mass by one step and discard states
whose label is not the one observed. Retain the unnormalized mass, so impossible paths are
represented by zero rather than an arbitrary posterior distribution.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan evolves a walk distribution by
row multiplication. This update includes a coarse observation mask. -/
noncomputable def observe (P : I → I → ℝ) (label : I → B) (a : I → ℝ) (b : B) (j : I) :=
  if label j=b then ∑ i,a i*P i j else 0

/-- **Filter a complete coarse history.** Read labels in order, preserving the mass of
paths that have agreed with every observation so far. The empty history retains the initial
law. This operation works for arbitrary finite real tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. The source describes successive walk
steps. This finite filter propagates a weighted subpopulation of compatible paths. -/
noncomputable def history (P : I → I → ℝ) (label : I → B) (a : I → ℝ) : List B → I → ℝ
  | [] => a
  | b::bs => history P label (observe P label a b) bs

/-- **Coarse path weight.** Starting at a specified label, multiply the successive coarse
transition entries along the observed label sequence. The last label is retained with the
weight, including the starting label for a zero-step path.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan uses finite walk transition
matrices. This record is used to compare a coarse path to its hidden lifts. -/
noncomputable def coarse (Q : B → B → ℝ) (b : B) : List B → B × ℝ
  | [] => (b,1)
  | c::cs => let z := coarse Q c cs; (z.1,Q b c*z.2)

private theorem scale (P : I → I → ℝ) (l : I → B) (a : I → ℝ) (r : ℝ) (L : List B) :
    history P l (fun i ↦ r*a i) L = fun j ↦ r*history P l a L j := by
  induction L generalizing a with
  | nil => rfl
  | cons b L ih =>
    have step : observe P l (fun i ↦ r*a i) b = fun j ↦ r*observe P l a b j := by
      funext j; unfold observe; split_ifs <;> simp [mul_assoc,mul_sum]
    simp only [history,step,ih]

/-- **One-step criterion for every observed path.** For finite hidden states with a label
map, fix a hidden row for each label. At every observed history the filtered row is exactly
the last label's prescribed row times the coarse path weight iff evolving any starting row
at each hidden endpoint agrees with the coarse transition times that endpoint's fiber row.
The prescribed rows must vanish off their label. The equivalence is algebraic; interpreting
the rows as conditional laws requires stochastic tables and normalized nonnegative fiber
rows. No positive-probability condition is imposed on the tested histories.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan gives the ordinary walk
evolution. This pathwise observation criterion for a family of lifted initial laws is derived
here. -/
theorem criterion (P : I → I → ℝ) (Q : B → B → ℝ) (label : I → B) (μ : B → I → ℝ)
    (fiber : ∀ b j, label j ≠ b → μ b j = 0) :
    (∀ b j, (∑ i,μ b i*P i j)=Q b (label j)*μ (label j) j) ↔
      ∀ b L j, history P label (μ b) L j=(coarse Q b L).2*μ (coarse Q b L).1 j := by
  constructor
  · intro one b L; induction L generalizing b with
    | nil => simp [history,coarse]
    | cons c L ih =>
      have step : observe P label (μ b) c=fun j ↦ Q b c*μ c j := by
        funext j; unfold observe; by_cases h : label j=c
        · simpa [h] using one b j
        · simp [h,fiber c j h]
      intro j; simp only [history,step,scale,ih,coarse]; ring
  · intro all b j; simpa [history,coarse,observe] using all b [label j] j

end MathlibExt.Probability.FiberFilterWalkIntertwining
