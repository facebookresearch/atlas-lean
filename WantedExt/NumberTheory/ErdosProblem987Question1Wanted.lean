/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 987, question 1
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem987Question1Wanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `EP-987`),
CC BY 4.0. -/
/-- The exponential sum `∑ j < n, exp (2π i k x j)`. -/
noncomputable def expSum (x : ℕ → ℝ) (k n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n, Complex.exp (↑(2 * Real.pi * (k : ℝ) * x j) * Complex.I)

/-- `A k = limsup (n → ∞) ‖expSum x k n‖`, taken in `EReal`. -/
noncomputable def Aseq (x : ℕ → ℝ) (k : ℕ) : EReal :=
  Filter.limsup (fun n : ℕ => ((‖expSum x k n‖ : ℝ) : EReal)) Filter.atTop

/-- For every sequence `x` with all terms in the open interval `(0, 1)`, `limsup (k → ∞) Aseq x k =
⊤`. -/
def conjecture : Prop :=
  ∀ x : ℕ → ℝ, (∀ j, 0 < x j ∧ x j < 1) →
    Filter.limsup (Aseq x) Filter.atTop = (⊤ : EReal)

-- Carried source audit `UM-00002427-Q001` (see the Moved/ record).

/--
Resolved true: Holds. Clunie (1967) proved A_k >> k^{1/2} for infinitely many k, for every
sequence in (0,1), so limsup_k A_k = inf; Tao gave an independent proof. Encoding (EReal limsup
over n of |sum_{j<n} e(k x_j)|, then limsup over k = top, with 0-indexing) matches. Upstream
FormalConjectures marks it solved with a Lean proof. This records external mathematics; no
external Lean proof was replayed or imported by this migration. Source: J. Clunie, On a problem
of Erdos, J. London Math. Soc. 42 (1967) 133-136, https://doi.org/10.1112/jlms/s1-42.1.133;
Erdos Problems #987, https://www.erdosproblems.com/987; formal-conjectures erdos_987.parts.i,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/987.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem987Question1`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.ErdosProblem987Question1Wanted
