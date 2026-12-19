/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.BoxFilling
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw

/-!
# Box-filling coalescence and its Bienaymé–Galton–Watson genealogy

Grosjean and Huillet, *On a coalescence process and its branching genealogy*,
J. Appl. Probab. 53(4) (2016), 1156–1165 (arXiv:1709.07633), Definitions 1–3 and
Propositions 1, 3 and 4 and Theorem 2 (preprint numbering).

The indexing here starts at zero: `p n` is the paper's mechanism at step `n + 1`, and starting
at box `i` means picking box `i + 1` of that step. The process conclusions also hold for
degenerate mechanisms, although the paper's general setup assumes `0 < f_n(0) < 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace MathlibExt.Probability.BoxFilling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Box-filling coalescence: independence and the one-box law** (Grosjean–Huillet,
Proposition 1 and the mean formula following it). In every row the sizes are independent with
common law `sizeLaw p n`, the mixture over the current group length of the convolution powers
of the previous size law. Its PGF composes the mechanisms in descending step order (outermost
first), and its value at zero is the probability of an empty box. The mean is the product of
the mechanism means, allowing infinity. For finite mechanism means the product can also be
written using the left derivatives at `1` of the mechanism PGFs, taken within `[0, 1]`. -/
theorem_wanted boxSize_iid (p : ℕ → PMF ℕ) (m : Ω → ℕ → ℕ → ℕ)
    (hIndep : iIndepFun (fun a : ℕ × ℕ => fun ω => m ω a.1 a.2) P)
    (hInput : ∀ n i, HasLaw (fun ω => m ω n i) (p n).toMeasure P) :
    (∀ n, iIndepFun (fun i ω => boxSize (m ω) n i) P) ∧
    (∀ n i, HasLaw (fun ω => boxSize (m ω) n i) (sizeLaw p n) P) ∧
    (∀ n i z, z ∈ Icc (0 : ℝ) 1 →
      pgf (fun ω => boxSize (m ω) n i) P z = composedPgf p 0 n z) ∧
    (∀ n i, P.real {ω | boxSize (m ω) n i = 0} = composedPgf p 0 n 0) ∧
    (∀ n i, (∫⁻ ω, (boxSize (m ω) n i : ℝ≥0∞) ∂P) =
      ∏ k ∈ Finset.range n, GaltonWatson.mean (p k).toMeasure) ∧
    (∀ k, GaltonWatson.mean (p k).toMeasure ≠ ∞ →
      HasDerivWithinAt (pgf id (p k).toMeasure) (GaltonWatson.mean (p k).toMeasure).toReal
        (Icc 0 1) 1) ∧
    (∀ n i, (∀ k < n, GaltonWatson.mean (p k).toMeasure ≠ ∞) →
      (∫ ω, (boxSize (m ω) n i : ℝ) ∂P) =
        ∏ k ∈ Finset.range n, derivWithin (pgf id (p k).toMeasure) (Icc 0 1) 1)

/-- **Strong supercriticality** (Grosjean–Huillet, Definition 2): when every mechanism has
infinite mean, the geometric means of expected box sizes converge to infinity. With a finite
limit, the comparison with `1` in `meanGrowth` gives the three usual regimes. -/
theorem_wanted tendsto_meanGrowth_top (p : ℕ → PMF ℕ)
    (h : ∀ k, GaltonWatson.mean (p k).toMeasure = ∞) :
    Tendsto (meanGrowth p) atTop (𝓝 ∞)

-- Offspring-count rows are countable; take their discrete measurable space for the tree laws.
local instance : MeasurableSpace (List (List ℕ)) := ⊤

/-- **The ordered ancestry of a specified box is a reversed-environment Galton–Watson tree**
(Grosjean–Huillet, Definition 3 and Theorem 2). For a box at time `N`, the offspring laws,
starting at the root, are `p (N - 1), …, p 0`. The first equality in law keeps all offspring
rows, including the sterile branches. The PGF at depth `d ≤ N` is `f_N ∘ ⋯ ∘ f_{N-d+1}`.
Whenever the chosen box has size `j` with positive probability, conditioning its ancestry on
that event is the same as conditioning the reversed tree to have `j` individuals at depth `N`.
In particular `j = 0` means no individuals at depth `N`, not that the root has no children. -/
theorem_wanted ancestralRows_hasLaw_reverse (p : ℕ → PMF ℕ) (m : Ω → ℕ → ℕ → ℕ)
    (hIndep : iIndepFun (fun a : ℕ × ℕ => fun ω => m ω a.1 a.2) P)
    (hInput : ∀ n i, HasLaw (fun ω => m ω n i) (p n).toMeasure P) (N i : ℕ) :
    HasLaw (fun ω => ancestralRows (m ω) N i 1) (forestLaw p N 1).toMeasure P ∧
    (∀ d ≤ N, ∀ z ∈ Icc (0 : ℝ) 1,
      pgf (generationSize 1 · d) (forestLaw p N 1).toMeasure z = composedPgf p (N - d) d z) ∧
    (∀ j, (forestLaw p N 1).toMeasure {rows | generationSize 1 rows N = j} =
      P {ω | boxSize (m ω) N i = j}) ∧
    (∀ j, P {ω | boxSize (m ω) N i = j} ≠ 0 →
      HasLaw (fun ω => ancestralRows (m ω) N i 1)
        (cond (forestLaw p N 1).toMeasure {rows | generationSize 1 rows N = j})
        (cond P {ω | boxSize (m ω) N i = j}))

/-! ### Exactly solvable mechanisms -/

/-- The generalized linear-fractional expression for nonzero `θ`. For `θ > 0`, at `z = c`
its value is the continuous extension from below (rather than Lean's real `0` raised to a
negative power). Only its values on the PGF interval are used. -/
private noncomputable def thetaPgf (c θ a b z : ℝ) : ℝ :=
  if z = c ∧ 0 < θ then c else c - (a * (c - z) ^ (-θ) + b) ^ (-1 / θ)

/-- The coefficient multiplying the transformed input after `n` compositions. -/
private def thetaA (a : ℕ → ℝ) (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, a k

/-- The constant term after `n` compositions: each `b k` is scaled by the slopes of the
subsequent steps. -/
private def thetaB (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, b k * ∏ l ∈ Finset.Ico (k + 1) n, a l

/-- **Composition of generalized linear-fractional mechanisms** (Grosjean–Huillet,
Proposition 3). When the stated expressions are the PGFs of the mechanisms, the same family
contains the size PGF, with the product of slopes and the weighted sum of intercepts. This
also gives the empty-box probability. The mean is `A` for `c > 1`, where normalization at `1`
takes place in the interior of the formula, and `A ^ (-1 / θ)` for `c = 1`. The endpoint case
includes the paper's homographic case (`θ = 1`, mean `1 / A`) and affine case (`θ = -1`). -/
theorem_wanted theta_sizeLaw (p : ℕ → PMF ℕ) (c θ : ℝ) (a b : ℕ → ℝ)
    (hc : 1 ≤ c) (hθ : |θ| ≤ 1) (hθ0 : θ ≠ 0) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k)
    (hf : ∀ k z, z ∈ Icc (0 : ℝ) 1 → pgf id (p k).toMeasure z = thetaPgf c θ (a k) (b k) z) :
    (∀ n z, z ∈ Icc (0 : ℝ) 1 →
      pgf id (sizeLaw p n) z = thetaPgf c θ (thetaA a n) (thetaB a b n) z) ∧
    (∀ n, (sizeLaw p n).real {0} = thetaPgf c θ (thetaA a n) (thetaB a b n) 0) ∧
    (1 < c → ∀ n, GaltonWatson.mean (sizeLaw p n) = ENNReal.ofReal (thetaA a n)) ∧
    (c = 1 → ∀ n, GaltonWatson.mean (sizeLaw p n) = ENNReal.ofReal (thetaA a n ^ (-1 / θ)))

/-- **The limiting `θ = 0` family** (Grosjean–Huillet, §3.1.3). Its mechanisms are
`1 - λₖ(1 - z)^{aₖ}`. The size PGF uses the product exponent and the intercept factors raised
to the products of subsequent exponents. The mean size is infinite after every positive
number of steps. -/
theorem_wanted thetaZero_sizeLaw (p : ℕ → PMF ℕ) (a lam : ℕ → ℝ)
    (ha : ∀ k, a k ∈ Ioo (0 : ℝ) 1) (hlam : ∀ k, lam k ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ k z, z ∈ Icc (0 : ℝ) 1 → pgf id (p k).toMeasure z = 1 - lam k * (1 - z) ^ a k) :
    ∀ n, let L := ∏ k ∈ Finset.range n, lam k ^ (∏ l ∈ Finset.Ico (k + 1) n, a l)
      (∀ z ∈ Icc (0 : ℝ) 1, pgf id (sizeLaw p n) z = 1 - L * (1 - z) ^ thetaA a n) ∧
      (sizeLaw p n).real {0} = 1 - L ∧ (0 < n → GaltonWatson.mean (sizeLaw p n) = ∞)

/-- The quadratic map of Grosjean–Huillet, before normalization. -/
private def quadraticMap (a b z : ℝ) : ℝ := a * (b + z) ^ 2 - b

open Function in
/-- **Normalized iterates of a quadratic map** (Grosjean–Huillet, Proposition 4).
For `a, b > 0` with `ab ≥ 1`, there exists a sequence of probability laws giving step PGFs
`f(f^[n](1) z) / f^[n+1](1)`; the size PGF is `f^[n](z) / f^[n](1)`, with the explicit formula
coming from conjugation to squaring. This includes the boundary `ab = 1`, when the probability
of an empty box is zero. The last two clauses give the empty-box probability and the mean. -/
theorem_wanted quadratic_sizeLaw (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a * b) :
    ∃ p : ℕ → PMF ℕ,
      (∀ n z, z ∈ Icc (0 : ℝ) 1 →
        pgf id (p n).toMeasure z = quadraticMap a b ((quadraticMap a b)^[n] 1 * z) /
          (quadraticMap a b)^[n + 1] 1) ∧
      (∀ n z, z ∈ Icc (0 : ℝ) 1 →
        pgf id (sizeLaw p n) z = (quadraticMap a b)^[n] z / (quadraticMap a b)^[n] 1 ∧
        pgf id (sizeLaw p n) z =
          ((a * (b + z)) ^ (2 ^ n : ℕ) - a * b) / ((a * (b + 1)) ^ (2 ^ n : ℕ) - a * b)) ∧
      (∀ n, (sizeLaw p n).real {0} =
        ((a * b) ^ (2 ^ n : ℕ) - a * b) / ((a * (b + 1)) ^ (2 ^ n : ℕ) - a * b)) ∧
      (∀ n, GaltonWatson.mean (sizeLaw p n) = ENNReal.ofReal
        ((2 ^ n : ℝ) * (a * (b + 1)) ^ (2 ^ n : ℕ) /
          ((b + 1) * ((a * (b + 1)) ^ (2 ^ n : ℕ) - a * b))))

end MathlibExt.Probability.BoxFilling
