/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.CoalescingBrownian

/-!
# A weak law for lengths of coalescing Brownian paths

The geometry acts on the independent paths *before* coalescence. The two infinite means
belong only to the ends of the line. In either geometry the weak law concerns a fixed
positive size class and elapsed time, not the expectation of the total or an observed count.

Source: Y. Shuai, “The site frequency spectrum for coalescing Brownian motion”,
*Stochastic Processes and their Applications* 180 (2025), 104521,
[doi:10.1016/j.spa.2024.104521](https://doi.org/10.1016/j.spa.2024.104521).
Numbering below is that of [arXiv:2308.07533v1](https://arxiv.org/abs/2308.07533v1).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace ProbabilityTheory.CoalescingBrownian

/-- For `0 < m < n`, each proper run length agrees almost everywhere with a measurable
function. The total length of the size class is finite almost surely. These are regularity
properties of the lengths in §1.3, not assertions about the finiteness of their means. -/
theorem_wanted properLength_regular {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} (D : Drivers n P) (g : Geometry)
    (hm : 0 < m) (hmn : m < n) :
    (∀ i : ℕ, AEMeasurable (D.branchLength g i m) P) ∧
      ∀ᵐ ω ∂P, D.totalLength g m ω ≠ ⊤

/-- Shuai, Proposition 1.1: a run on the line with a neighbor on either side has expected
duration `1/n²`. Label `i` here is label `i+1` in the paper. -/
theorem_wanted interior_branch_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n i m : ℕ} (D : Drivers n P) (hm : 0 < m)
    (hi : 0 < i) (hi' : i + m < n) :
    ∫⁻ ω, D.branchLength .line i m ω ∂P = 1 / (n : ℝ≥0∞) ^ 2

/-- Each end run has infinite mean on the line (§1.3, after Proposition 1.1), including
when `m=n-1` and there are no interior starts. No such assertion is made for the circle. -/
theorem_wanted edge_branch_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} (D : Drivers n P) (hm : 0 < m) (hmn : m < n) :
    (∫⁻ ω, D.branchLength .line 0 m ω ∂P) = ⊤ ∧
      (∫⁻ ω, D.branchLength .line (n - m) m ω ∂P) = ⊤

/-- For fixed `m > 0`, the scaled left and right linear edge lengths each converge to zero
in probability (§4.2). For each finite positive threshold the event includes equality and,
when `n > 0`, an infinite length. The infinite expectations are stated in `edge_branch_mean`. -/
theorem_wanted edgeLength_negligible {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (D : ∀ n, Drivers n (P n)) (rightEnd : Bool) {m : ℕ} (hm : 0 < m) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n (scaledLengthTail n ε
      ((D n).branchLength .line (if rightEnd then n - m else 0) m))) atTop (𝓝 0)

/-- **Weak law for the site frequency spectrum of coalescing Brownian motion.** Start `n` coalescing
Brownian particles from the ordered grid on the line or on the circle (`Drivers n`), and let `Lₙ,ₘ`
(`totalLength g m`) be the total length of the branches of their genealogy that support exactly `m`
particles. On the line and on the circle, for each fixed `m ≥ 1`, `n Lₙ,ₘ` converges to one in
probability. Only each row's law enters this formulation; no coupling between different sample sizes
is assumed. The real deviation uses `Lₙ,ₘ.toReal`; zero is assigned to the finitely many rows
`n ≤ m`. Almost-sure finiteness in each proper row is the separate assertion `properLength_regular`,
not a conclusion of this limit.

Source: Y. Shuai, “The site frequency spectrum for coalescing Brownian motion”, *Stochastic
Processes and their Applications* 180 (2025), 104521, Theorem 1.1 (numbering of
arXiv:2308.07533v1). -/
theorem_wanted totalLength_weakLaw {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (D : ∀ n, Drivers n (P n)) (g : Geometry) {m : ℕ} (hm : 0 < m) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      P n {ω | ε ≤ |(n : ℝ) * ((D n).totalLength g m ω).toReal - 1|}) atTop (𝓝 0)

end ProbabilityTheory.CoalescingBrownian
