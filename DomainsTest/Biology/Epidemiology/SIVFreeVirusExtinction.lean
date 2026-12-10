/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SIVFreeVirusExtinction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for SIV free-virus extinction probabilities

The theorem is exercised on two non-degenerate instances: a subcritical one
(`β = 1, μ = 2, α = 2, ω = 1, δ = 1`, so `R0 = 1 / 2 ≤ 1`) where the iterates
converge to `(1, 1)`, and a supercritical one
(`β = μ = α = ω = δ = 1`, so `R0 = 2 > 1`) where they converge to the closed
forms, which satisfy the fixed-point equation and lie in `(0, 1)²`, with the
extinction probability from `2` infected hosts and `3` virions given by
`q₁ ^ 2 * q₂ ^ 3`. A numeric corollary bounds the closed form `q₁ < 3 / 4` on
the supercritical instance.

Sources: E. Milliken, "The Probability of Extinction of Infectious Salmon Anemia
Virus in One and Two Patches", Bulletin of Mathematical Biology 79 (2017),
2887–2904, https://doi.org/10.1007/s11538-017-0355-5 (published version of
arXiv:1611.04406); E. Milliken, "The probability of extinction of ISAv in one and
two patches", arXiv 2016, Theorem 2.1 (multitype branching extinction criterion)
and Section 3 (one-patch SIV model, generating function and closed-form extinction
probabilities), https://doi.org/10.48550/arXiv.1611.04406.
-/

@[expose] public section

namespace DomainsTest.Biology.SIVFreeVirusExtinction

open Filter Topology
open WantedExt.Biology.SIVFreeVirusExtinctionWanted

private theorem hsub_R0 : R0 1 2 2 1 1 ≤ 1 := by
  unfold R0
  norm_num

private theorem hsup_R0 : 1 < R0 1 1 1 1 1 := by
  unfold R0
  norm_num

example (i j : Fin 2) : 0 < meanMatrix 1 2 2 1 1 i j :=
  (extinctionProb_closedForm 1 2 2 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1 i j

example (i j : Fin 2) : 0 < meanMatrix 1 1 1 1 1 i j :=
  (extinctionProb_closedForm 1 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1 i j

example : Tendsto (fun n : ℕ => (offspringGF 1 2 2 1 1)^[n] (0, 0)) atTop
    (𝓝 (1, 1)) :=
  (extinctionProb_closedForm 1 2 2 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1 hsub_R0

example : Tendsto (fun n : ℕ => (offspringGF 1 1 1 1 1)^[n] (0, 0)) atTop
    (𝓝 (q1closed 1 1 1 1 1, q2closed 1 1 1 1 1)) :=
  ((extinctionProb_closedForm 1 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2 hsup_R0).1

example : offspringGF 1 1 1 1 1 (q1closed 1 1 1 1 1, q2closed 1 1 1 1 1)
    = (q1closed 1 1 1 1 1, q2closed 1 1 1 1 1) :=
  ((extinctionProb_closedForm 1 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2 hsup_R0).2.1

example : 0 < q1closed 1 1 1 1 1 ∧ q1closed 1 1 1 1 1 < 1 ∧
    0 < q2closed 1 1 1 1 1 ∧ q2closed 1 1 1 1 1 < 1 := by
  have h := (extinctionProb_closedForm 1 1 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2 hsup_R0
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

example : Tendsto
    (fun n : ℕ => ((offspringGF 1 1 1 1 1)^[n] (0, 0)).1 ^ 2 *
      ((offspringGF 1 1 1 1 1)^[n] (0, 0)).2 ^ 3)
    atTop (𝓝 ((q1closed 1 1 1 1 1) ^ 2 * (q2closed 1 1 1 1 1) ^ 3)) :=
  ((extinctionProb_closedForm 1 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2 hsup_R0).2.2.2.2.2.2 2 3

example : q1closed 1 1 1 1 1 < 3 / 4 := by
  have h8 : (5 / 2 : ℝ) < Real.sqrt 8 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  unfold q1closed Sbar
  norm_num
  linarith [h8]

end DomainsTest.Biology.SIVFreeVirusExtinction
