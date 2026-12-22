/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Ruzsa's limit-existence conjecture for square-difference-free sets

Records Ruzsa's 1984 conjecture that $\lim_{N \to \infty} (\log r(N)) / (\log N)$ exists,
where $r(N)$ is the maximum size of a subset of $\{1, \dots, N\}$ containing no two elements
whose difference is a positive square (optimization constant `4b`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Additive.FurstenbergSarkozyLimitWanted

/-- **Square-difference-free finite set of natural numbers.** A finite set $A \subseteq \mathbb{N}$
is square-difference-free if no two elements $a, b \in A$ satisfy $a = b + k^2$ for any integer
$k \ge 1$ (equivalently, no positive difference between elements of $A$ is a nonzero square). -/
def IsSquareDiffFree (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ k : ℕ, 1 ≤ k → a ≠ b + k ^ 2

/-- **Maximum size of a square-difference-free subset of $\{1, \dots, N\}$.** For a natural
number $N$, `maxSquareDiffFreeCard N` is the largest cardinality $r(N)$ of a square-difference-free
subset $A \subseteq \{1, \dots, N\}$ (the set of achievable sizes is nonempty, containing $0$
via $\emptyset$, and bounded above by $N$). -/
noncomputable def maxSquareDiffFreeCard (N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsSquareDiffFree A ∧ A.card = m}

/-- **Ruzsa's limit-existence conjecture for square-difference-free sets.** There exists a real
number $c$ such that $(\log r(N)) / (\log N) \to c$ as $N \to \infty$, where $r(N)$ is
`maxSquareDiffFreeCard N`.

Classically $1/2 \le \liminf (\log r(N))/(\log N) \le \limsup (\log r(N))/(\log N) \le 1$.
As of 13 December 2026, *Optimization Constants in Mathematics* (constant 4b, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records lower bounds up to
$0.7580758$ (Naslund, Hexagon preprint, 7 October 2026, with an unrefereed refinement to
$0.75807646554$ by L. Chen, 7 December 2026) and an unrefereed preprint claiming a power-saving
upper bound $r(N) \le C N^{1 - c_0}$ (OpenAI, 24 September 2026), while existence of the limit
(conjectured by Ruzsa, 1984) remains open; this `theorem_wanted` target neither proves nor assumes
it.

Source: H. Furstenberg, *Ergodic behavior of diagonal measures and a theorem of Szemerédi on
arithmetic progressions*, J. Analyse Math. **31** (1977), 204–256,
https://doi.org/10.1007/BF02813304; A. Sárközy, *On difference sets of sequences of integers. I*,
Acta Math. Acad. Sci. Hungar. **31** (1978), 125–149; I. Z. Ruzsa, *Difference sets without
squares*, Period. Math. Hungar. **15** (1984), 205–209; E. Naslund, *Square-difference-free sets of
exponent 0.7580758*, https://hexagonmath.org/2610.00151v1 (7 October 2026, preprint); L. Chen,
*Simultaneous local square-difference avoidance*,
https://github.com/Udkam/ruzsa-square-difference-research/tree/0f1d727226faf2e2922d5e8f5a22d21046144410
(7 December 2026, unrefereed); OpenAI, *A power saving for square-difference-free sets* (unrefereed
preprint, 24 September 2026),
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf;
D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026),
constant 4b at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/4b.md. -/
public theorem_wanted furstenbergSarkozyExponentLimit_exists :
    ∃ c : ℝ, Filter.Tendsto
      (fun N : ℕ => Real.log (maxSquareDiffFreeCard N : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds c)

end MathlibExt.Combinatorics.Additive.FurstenbergSarkozyLimitWanted
