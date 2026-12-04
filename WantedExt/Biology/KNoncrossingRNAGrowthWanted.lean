/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic

@[expose] public section

namespace WantedExt.Biology.KNoncrossingRNAGrowthWanted

open FormalMultilinearSeries Filter Topology
open scoped BigOperators

/-- A diagram on `n` vertices: a set of arcs `(i, j)` with `i < j` in which every
vertex lies in at most one arc. Vertices are `Fin n` (0-based); the source uses
`{1, …, n}`. -/
def IsDiagram (n : ℕ) (D : Finset (Fin n × Fin n)) : Prop :=
  (∀ a ∈ D, a.1 < a.2) ∧
    ∀ a ∈ D, ∀ b ∈ D, a ≠ b →
      a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

/-- `D` contains `k` mutually crossing arcs, that is, arcs
`(i_1, j_1), …, (i_k, j_k)` with `i_1 < ⋯ < i_k < j_1 < ⋯ < j_k`. -/
def HasMutuallyCrossing (k n : ℕ) (D : Finset (Fin n × Fin n)) : Prop :=
  ∃ t : Fin k → Fin n × Fin n,
    (∀ s, t s ∈ D) ∧
      StrictMono (fun s => (t s).1) ∧
      StrictMono (fun s => (t s).2) ∧
      ∀ s₁ s₂, (t s₁).1 < (t s₂).2

/-- A `k`-noncrossing diagram: a diagram with no `k` mutually crossing arcs. -/
def IsKNoncrossing (k n : ℕ) (D : Finset (Fin n × Fin n)) : Prop :=
  IsDiagram n D ∧ ¬ HasMutuallyCrossing k n D

/-- A `k`-noncrossing RNA structure: a `k`-noncrossing diagram with no `1`-arcs,
i.e. no arc joining consecutive vertices. `k = 2` gives RNA secondary
structures; `k ≥ 3` allows pseudoknots. -/
def IsRNAStructure (k n : ℕ) (D : Finset (Fin n × Fin n)) : Prop :=
  IsKNoncrossing k n D ∧ ∀ a ∈ D, a.2.val ≠ a.1.val + 1

/-- A perfect matching: a diagram in which every vertex lies in exactly one arc. -/
def IsPerfectMatching (n : ℕ) (D : Finset (Fin n × Fin n)) : Prop :=
  IsDiagram n D ∧ ∀ v : Fin n, ∃ a ∈ D, a.1 = v ∨ a.2 = v

open Classical in
/-- `S_k(n)`: the number of `k`-noncrossing RNA structures on `n` vertices. -/
noncomputable def S (k n : ℕ) : ℕ :=
  (Finset.univ.filter (IsRNAStructure k n)).card

open Classical in
/-- `f_k(m, 0)`: the number of `k`-noncrossing perfect matchings on `m` points
(`0` for odd `m`, where no perfect matching exists). -/
noncomputable def f (k m : ℕ) : ℕ :=
  (Finset.univ.filter (fun D => IsKNoncrossing k m D ∧ IsPerfectMatching m D)).card

/-- Coefficients of `∑ₙ f_k(2n,0) z^{2n}`: `f_k(m, 0)` at even `m`, else `0`. -/
noncomputable def matchingCoeffs (k : ℕ) : ℕ → ℝ :=
  fun m => if m % 2 = 0 then (f k m : ℝ) else 0

/-- Coefficients of `∑ₙ S_k(n) z^n`. -/
noncomputable def rnaCoeffs (k : ℕ) : ℕ → ℝ :=
  fun n => (S k n : ℝ)

/-- Coefficients of `∑ₙ S_k(n) z^n` over `ℂ`. -/
noncomputable def rnaCoeffsC (k : ℕ) : ℕ → ℂ :=
  fun n => (S k n : ℂ)

/-- `ρ` as a function of the radius `r`: `(1 + r⁻¹)/2 - √(((1 + r⁻¹)/2)² - 1)`. -/
noncomputable def rho (r : ℝ) : ℝ :=
  (1 + r⁻¹) / 2 - Real.sqrt (((1 + r⁻¹) / 2) ^ 2 - 1)

/-- **Exponential growth rate of `k`-noncrossing RNA structures.**
Let `k ≥ 2` and let `r > 0` be the radius of convergence of
`∑ₙ f_k(2n,0) z^{2n}`. Then:
- (functional equation, Lemma 1 at `w = 1`) for real `z` with `|z| < ρ(r)`,
  `∑ₙ S_k(n) z^{n+1} = ∑ₙ f_k(2n,0) (z / (z^2 - z + 1))^{2n+1}`;
- `∑ₙ S_k(n) z^n` has radius of convergence `ρ(r)`, over `ℝ` and over `ℂ`;
- `+ρ(r)` is a real dominant singularity: the complex generating-function germ
  does not extend analytically through it;
- `S_k(n)^{1/n} → 1 / ρ(r)`.
Moreover `f_2(2n,0)` is the `n`-th Catalan number, the `k = 2` matching series
has radius `1/2`, and `(ρ(1/2))⁻¹ = (3 + √5)/2`, giving the unconditional
growth rate `(3 + √5)/2`; and `f_3(2n,0) = C_{n+2} C_n - C_{n+1}^2`, the
`k = 3` matching series has radius `1/4`, and `(ρ(1/4))⁻¹ = (5 + √21)/2`,
giving the unconditional growth rate `(5 + √21)/2`.

The positivity `0 < r` is the source's standing setup (its proof shows
`r_k ≤ 1/2` from the Catalan lower bound); the page writes `r_k⁻¹` in the
formula for `ρ_k`.

Sources: E. Y. Jin and C. M. Reidys, "Asymptotic Enumeration of RNA Structures
with Pseudoknots", arXiv:0706.3137 (2007), Definition 1, Theorem 1, Lemma 1 and
Theorem 2, https://doi.org/10.48550/arXiv.0706.3137. Published version: Bulletin
of Mathematical Biology 70 (2008), 951–970,
https://doi.org/10.1007/s11538-007-9265-2. -/
public theorem_wanted growthRate (k : ℕ) (hk : 2 ≤ k) (r : ℝ) (hr : 0 < r)
    (hrad : (ofScalars ℝ (matchingCoeffs k)).radius = ENNReal.ofReal r) :
    (∀ z : ℝ, |z| < rho r →
      (∑' n : ℕ, (S k n : ℝ) * z ^ (n + 1)) =
        ∑' n : ℕ, (f k (2 * n) : ℝ) * (z / (z ^ 2 - z + 1)) ^ (2 * n + 1)) ∧
    (ofScalars ℝ (rnaCoeffs k)).radius = ENNReal.ofReal (rho r) ∧
    (ofScalars ℂ (rnaCoeffsC k)).radius = ENNReal.ofReal (rho r) ∧
    (¬ ∃ (s : Set ℂ) (hs : s ∈ 𝓝 (↑(rho r) : ℂ)) (g : ℂ → ℂ),
      AnalyticOn ℂ g s ∧
        Set.EqOn g (fun z : ℂ => ∑' n : ℕ, rnaCoeffsC k n * z ^ n)
          (Metric.ball (0 : ℂ) (rho r) ∩ s)) ∧
    Tendsto (fun n : ℕ => Real.rpow (S k n : ℝ) ((n : ℝ)⁻¹)) atTop (𝓝 (rho r)⁻¹) ∧
    (∀ n : ℕ, f 2 (2 * n) = catalan n) ∧
    (ofScalars ℝ (matchingCoeffs 2)).radius = ENNReal.ofReal (1 / 2) ∧
    (rho (1 / 2))⁻¹ = (3 + Real.sqrt 5) / 2 ∧
    Tendsto (fun n : ℕ => Real.rpow (S 2 n : ℝ) ((n : ℝ)⁻¹)) atTop
      (𝓝 ((3 + Real.sqrt 5) / 2)) ∧
    (∀ n : ℕ, f 3 (2 * n) = catalan (n + 2) * catalan n - catalan (n + 1) ^ 2) ∧
    (ofScalars ℝ (matchingCoeffs 3)).radius = ENNReal.ofReal (1 / 4) ∧
    (rho (1 / 4))⁻¹ = (5 + Real.sqrt 21) / 2 ∧
    Tendsto (fun n : ℕ => Real.rpow (S 3 n : ℝ) ((n : ℝ)⁻¹)) atTop
      (𝓝 ((5 + Real.sqrt 21) / 2))

end WantedExt.Biology.KNoncrossingRNAGrowthWanted
