/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Variables
public import MathlibExt.GameTheory.MixedNashExistence

@[expose] public section

namespace MetaMathlibExt

open Convexity Finset MvPolynomial
open MathlibExt.GameTheory.MixedNashExistence

open Classical in
/-- **Expected-cost and deviation-cost polynomials of a finite game.** For finitely many
players with finite strategy sets and real costs, there are polynomials `E i` and `D i a`
in one real variable per player–strategy pair. `E i` sums each pure-profile cost times the
product of all selected variables; `D i a` sums over profiles playing `a` at `i`, omitting
`i` from the product. Each `E i` is linear, hence affine, in every player's whole block:
its coefficient polynomials omit that block. `D i a` omits player `i`'s block.
At independent standard-simplex profiles these polynomials give the expected cost and the
expected cost after replacing player `i`'s strategy by the point mass at `a`, respectively.
The numerical costs are passed directly to `expectedPayoff`. No nonemptiness hypothesis on
strategy sets is needed; empty sums are zero and empty products are one.

Source: Ruchira S. Datta, *Universality of Nash Equilibria*, Mathematics of Operations Research
28(3) (2003), 424–432, §2 and §3, equation (4). -/
theorem_wanted exists_expectedCost_deviationCost_polynomials
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (c : ι → (∀ j, A j) → ℝ) :
    ∃ (E : ι → MvPolynomial (Σ j, A j) ℝ)
      (D : (i : ι) → A i → MvPolynomial (Σ j, A j) ℝ),
      (∀ i, E i = ∑ s : (∀ j, A j), C (c i s) * ∏ j, X ⟨j, s j⟩) ∧
      (∀ i (a : A i), D i a =
        ∑ s ∈ univ.filter (fun s : (∀ j, A j) => s i = a),
          C (c i s) * ∏ j ∈ univ.erase i, X ⟨j, s j⟩) ∧
      (∀ i j, ∃ q : A j → MvPolynomial (Σ k, A k) ℝ,
        (∀ b, ∀ v ∈ (q b).vars, v.1 ≠ j) ∧
          E i = ∑ b : A j, X ⟨j, b⟩ * q b) ∧
      (∀ i (a : A i), ∀ v ∈ (D i a).vars, v.1 ≠ i) ∧
      (∀ (σ : ∀ j, StdSimplex ℝ (A j)) (i : ι),
        eval (fun v => (σ v.1).weights v.2) (E i) = expectedPayoff c σ i) ∧
      (∀ (σ : ∀ j, StdSimplex ℝ (A j)) (i : ι) (a : A i),
        eval (fun v => (σ v.1).weights v.2) (D i a) =
          expectedPayoff c (Function.update σ i (StdSimplex.single a)) i)

end MetaMathlibExt
