/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.SeedChainExtendWanted

open Cslib.Bioinformatics.Assembly.DeBruijn
open Filter
open scoped BigOperators

/-- The DNA alphabet has four letters. -/
abbrev DNA := Fin 4

/-- A reference and query of the prescribed lengths; coordinates start at zero. -/
abbrev Sample (n m k : ℕ) :=
  (Fin (n + k - 1) → DNA) × (Fin (m + k - 1) → DNA)

/-- Uniform reference letters, followed by independent substitutions, uniformly to one
of the other three letters. The query's local coordinate `t` is homologous to `p + t`.
For `k,m ≥ 1` and `p + m ≤ n`, the copied substring lies inside the reference. -/
noncomputable def sampleWeight (θ : ℝ) (n m k p : ℕ) (ω : Sample n m k) : ℝ :=
  (1 / 4 : ℝ) ^ (n + k - 1) *
    ∏ t : Fin (m + k - 1),
      if ω.2 t = (List.ofFn ω.1).getD (p + t.val) 0 then 1 - θ else θ / 3

/-- Expectation under the finite substitution model, for `0 ≤ θ ≤ 1` and valid lengths
and substring placement. A finite sum avoids any measurability assumptions. -/
noncomputable def expected (θ : ℝ) (n m k p : ℕ) (f : Sample n m k → ℝ) : ℝ := by
  classical
  exact ∑ ω : Sample n m k, sampleWeight θ n m k p ω * f ω

/-- Equal seed occurrences, with the query coordinate translated to the reference.
The windows themselves are the prerequisite's `kmers`, retaining repeated occurrences. -/
def anchors (k p : ℕ) (S Q : List DNA) : Finset (ℕ × ℕ) :=
  (((Finset.range (kmers k S).length).product
      (Finset.range (kmers k Q).length)).filter fun a =>
        (kmers k S).getD a.1 [] = (kmers k Q).getD a.2 []).image
    (fun a => (a.1, p + a.2))

/-- A chain's anchors increase strictly in both coordinates; overlap is permitted. -/
def IsChain (k p : ℕ) (S Q : List DNA) (chain : List (ℕ × ℕ)) : Prop :=
  (∀ a ∈ chain, a ∈ anchors k p S Q) ∧
    chain.Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2)

/-- Linear-span score; the empty chain has score zero. -/
noncomputable def score (ζ : ℝ) (chain : List (ℕ × ℕ)) : ℝ :=
  (chain.length : ℝ) - ζ *
    (((chain.getLastD (0, 0)).1 - (chain.headD (0, 0)).1 : ℕ) +
      ((chain.getLastD (0, 0)).2 - (chain.headD (0, 0)).2 : ℕ))

/-- Optimality is against every valid chain, including every tied optimizer. -/
def IsOptimal (k p : ℕ) (ζ : ℝ) (S Q : List DNA)
    (chain : List (ℕ × ℕ)) : Prop :=
  IsChain k p S Q chain ∧
    ∀ other, IsChain k p S Q other → score ζ other ≤ score ζ chain

/-- Anchor diagonals and the open gaps between consecutive anchors, with no extension
past the endpoints. `Ico` makes an overlapping gap empty. -/
def alignable (k : ℕ) (chain : List (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (chain.toFinset.biUnion fun a =>
    (Finset.range k).image fun t => (a.1 + t, a.2 + t)) ∪
  ((chain.zip chain.tail).toFinset.biUnion fun ab =>
    (Finset.Ico (ab.1.1 + k) ab.2.1).product
      (Finset.Ico (ab.1.2 + k) ab.2.2))

/-- Fraction of homologous base pairs lying in alignable regions. The denominator is
the query's base length, rather than its number of seeds. Empty queries give zero. -/
noncomputable def recoverability (k p queryLength : ℕ) (chain : List (ℕ × ℕ)) : ℝ :=
  ((Finset.Ico p (p + queryLength)).filter
    (fun x => (x, x) ∈ alignable k chain)).card / (queryLength : ℝ)

/-- Dynamic-programming cells in a nonempty gap, including its boundary row and column.
If either interval is empty, no gap rectangle is extended. -/
def gapCost (k : ℕ) (a b : ℕ × ℕ) : ℕ :=
  let dx := b.1 - (a.1 + k)
  let dy := b.2 - (a.2 + k)
  if dx = 0 ∨ dy = 0 then 0 else (dx + 1) * (dy + 1)

/-- Extension work: copying anchor bases and quadratic DP in consecutive gaps. -/
def extensionCost (k : ℕ) (chain : List (ℕ × ℕ)) : ℕ :=
  k * chain.length + ((chain.zip chain.tail).map fun ab => gapCost k ab.1 ab.2).sum

/-- Work scale of optimal linear-gap chaining with sorting and range maxima over the
`A` anchors: `A(1 + ln(1 + A))`. This excludes seed construction. -/
noncomputable def chainingCost (k p : ℕ) (S Q : List DNA) : ℝ :=
  let A : ℝ := (anchors k p S Q).card
  A * (1 + Real.log (1 + A))

/-- Mutation exponent, with logarithm to base four. -/
noncomputable def alpha (θ : ℝ) : ℝ := -Real.logb 4 (1 - θ)

/-- Integer realization of the logarithmic seed length. -/
noncomputable def seedLength (C : ℝ) (n : ℕ) : ℕ := ⌈C * Real.logb 4 n⌉₊

/-- The gap scale from the average-case analysis. -/
noncomputable def gapScale (θ C : ℝ) (n : ℕ) : ℝ :=
  (50 / 8 : ℝ) * C * Real.logb 4 n * Real.log n * (n : ℝ) ^ (C * alpha θ)

/-- The linear-gap parameter `1 / (6 g(n))`. -/
noncomputable def gapParameter (θ C : ℝ) (n : ℕ) : ℝ := 1 / (6 * gapScale θ C n)

/-- Asymptotic query sizes and valid substring placements. The first clause is
`m = Ω(n^(2 C α + ε))`; the other clauses ensure a nonempty shorter query. -/
def AdmissibleFamily (θ C ε : ℝ) (m p : ℕ → ℕ) : Prop :=
  (fun n : ℕ => (n : ℝ) ^ (2 * C * alpha θ + ε)) =O[atTop]
    (fun n => (m n : ℝ)) ∧
  ∀ᶠ n : ℕ in atTop, 1 ≤ m n ∧ m n < n ∧ p n + m n ≤ n

/-- Arbitrary choices of optimal chains at each input size and each sample. -/
def OptimalChoices (θ C : ℝ) (m p : ℕ → ℕ)
    (choose : (n : ℕ) → Sample n (m n) (seedLength C n) → List (ℕ × ℕ)) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ ω,
    IsOptimal (seedLength C n) (p n) (gapParameter θ C n)
      (List.ofFn ω.1) (List.ofFn ω.2) (choose n ω)

/-- The three expected bounds, uniformly over the choice of an optimal-chain selector.
The recovery clause is the one-sided meaning of `E R ≥ 1 - O(1 / √m)`. -/
def ExpectedBounds (θ C : ℝ) (m p : ℕ → ℕ) : Prop :=
  ∀ choose : (n : ℕ) → Sample n (m n) (seedLength C n) → List (ℕ × ℕ),
    OptimalChoices θ C m p choose →
    ((fun n => expected θ n (m n) (seedLength C n) (p n)
      (fun ω => (extensionCost (seedLength C n) (choose n ω) : ℝ))) =O[atTop]
        (fun n => (m n : ℝ) * (n : ℝ) ^ (C * alpha θ) * Real.log n)) ∧
    ((fun n => expected θ n (m n) (seedLength C n) (p n)
      (fun ω => chainingCost (seedLength C n) (p n) (List.ofFn ω.1) (List.ofFn ω.2)))
        =O[atTop] (fun n => (m n : ℝ) * (n : ℝ) ^ (-C * alpha θ) * Real.log (m n))) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      1 - K / Real.sqrt (m n) ≤ expected θ n (m n) (seedLength C n) (p n)
        (fun ω => recoverability (seedLength C n) (p n) (m n + seedLength C n - 1)
          (choose n ω)))

/-- Total work with the reference already indexed: query seed construction, chaining,
and extension. The reference's initial seeding cost is excluded. -/
noncomputable def totalCost (C : ℝ) (n m p : ℕ)
    (ω : Sample n m (seedLength C n)) (chain : List (ℕ × ℕ)) : ℝ :=
  ((m + seedLength C n - 1) * seedLength C n : ℕ) +
    chainingCost (seedLength C n) p (List.ofFn ω.1) (List.ofFn ω.2) +
    (extensionCost (seedLength C n) chain : ℝ)

/-- Expected runtime and recoverability of k-mer seed-chain-extend under the uniform
DNA substitution model, with the longer string already seeded. For `0 < θ < 0.206`,
`α = -log₄(1 - θ)`, `C > 2/(1 - 2α)`, and `m = Ω(n^(2 C α + ε)) < n`, extension
takes expected `O(m n^(C α) ln n)` work, optimal chaining takes expected
`O(m n^(-C α) ln m)` work, and every optimal-chain selector has expected recoverability
at least `1 - O(1/√m)`. Extension covers only the chained anchors and intervening gaps.

The natural seed length uses `⌈C log₄ n⌉`; thus `4^k = n^C` and
`(1-θ)^k = n^(-C α)` are exact when `C log₄ n` is integral and otherwise hold up to
bounded multiplicative factors. The source's mutation domain `0 < θ < 1`, nonempty query
sizes, and placement inside the reference are explicit. Substitutions choose uniformly among
the three different letters. Costs count standard seed, range-maximum chaining, and
quadratic DP work, rather than a particular implementation's wall-clock time.

For every positive tolerance, `C α` can be chosen within that tolerance above
`2α/(1-2α)` and strictly below `2.43 θ`, giving expected total `O(m n^(2.43 θ) ln n)`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost
O(m log n) time through an average-case analysis of the seed-chain-extend heuristic",
Genome Research (2023), Results (mutation model and modeling seed-chain-extend),
Theorems 1 and 6, Corollary 3, and Lemmas 7–9, https://doi.org/10.1101/gr.277637.122. -/
public theorem_wanted expected_runtime_recoverability (θ : ℝ)
    (hθ : 0 < θ) (hdivergence : θ < 0.206) :
  (∀ C ε : ℝ, 2 / (1 - 2 * alpha θ) < C → 0 < ε →
    ∀ m p : ℕ → ℕ, AdmissibleFamily θ C ε m p → ExpectedBounds θ C m p) ∧
  (∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    2 / (1 - 2 * alpha θ) < C ∧
    2 * alpha θ / (1 - 2 * alpha θ) ≤ C * alpha θ ∧
    C * alpha θ < 2 * alpha θ / (1 - 2 * alpha θ) + δ ∧
    C * alpha θ < 2.43 * θ ∧
    ∀ ε : ℝ, 0 < ε → ∀ m p : ℕ → ℕ, AdmissibleFamily θ C ε m p →
      ∀ choose : (n : ℕ) → Sample n (m n) (seedLength C n) → List (ℕ × ℕ),
        OptimalChoices θ C m p choose →
        (fun n => expected θ n (m n) (seedLength C n) (p n)
          (fun ω => totalCost C n (m n) (p n) ω (choose n ω))) =O[atTop]
            (fun n => (m n : ℝ) * (n : ℝ) ^ (2.43 * θ) * Real.log n))

end WantedExt.Biology.SeedChainExtendWanted
