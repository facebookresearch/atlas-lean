/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Heuristic polynomial time under dominated reductions -/

public section

namespace Cslib.Complexity.Distributional

open scoped NNReal ENNReal
open Cslib.Turing.SingleTapeTM (PolyTimeComputable)

private abbrev Word := List Bool

/-- **Polynomially weighted mass of incorrect answers.**
Fix a probability mass function $\mu$ on all finite binary words, a language predicate $L$, a
Boolean decision rule $A$, and a polynomial $p$ with nonnegative real coefficients. The weighted
error is the possibly infinite sum of $\mu(x)p(|x|)$ over the words on which $A(x)\ne L(x)$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definitions 15.6 and 15.10 and Theorem 15.11, pp. 274, 276–277,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text requires finite total error weighted by every polynomial in input length and
transfers this heuristic condition through a length-balanced dominated reduction. The
extended-real weighted sum using polynomials with nonnegative real coefficients and
probability mass on finite bitstrings is defined here. -/
@[expose] noncomputable def weightedError (μ : PMF (List Bool)) (L A : List Bool → Bool)
    (p : Polynomial ℝ≥0) : ℝ≥0∞ :=
  ∑' x, if A x = L x then 0 else μ x * ↑(p.eval (x.length : ℝ≥0))

/-- **Heuristic polynomial time for a distributional decision problem.**
For a binary language $L$ and a probability mass function $\mu$ on finite bitstrings, there is a
finite-state deterministic single-tape machine, with binary symbols and a blank, that halts on
every input within a polynomial in its length. Its answer is the first output bit, or false for
empty output. For every polynomial $p$ with nonnegative real coefficients the sum of
$\mu(x)p(|x|)$ over its mistakes on $L$ is finite. The same machine works for all $p$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definitions 15.6 and 15.10 and Theorem 15.11, pp. 274, 276–277,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text requires finite total error weighted by every polynomial in input length and
transfers this heuristic condition through a length-balanced dominated reduction. The
first-output-bit convention and deterministic single-tape implementation for all weights are
specified here. -/
@[expose] def HeuristicPolyTime (L : List Bool → Bool) (μ : PMF (List Bool)) : Prop :=
  ∃ g : List Bool → List Bool, Nonempty (PolyTimeComputable g) ∧
    ∀ p, weightedError μ L (fun x => (g x).headD false) p < ⊤

/-- **Length balance and domination for a distributional reduction.**
Let $L,K$ be languages over the binary alphabet, $\mu,\nu$ probability masses on its finite
words, and $f$ a map on those words. A deterministic single-tape machine using binary symbols
and a blank computes $f$ in worst-case polynomial time. Membership satisfies $L(x)=K(f(x))$.
There must be polynomials $b,d$ with nonnegative real coefficients such that $|x|\le b(|f(x)|)$
for every input and $(f_*\mu)(y)\le \nu(y)d(|y|)$ for every output. The mass $(f_*\mu)(y)$
sums $\mu$ over the whole fiber of $y$; injectivity and efficient sampling are not required.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definitions 15.6 and 15.10 and Theorem 15.11, pp. 274, 276–277,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text requires finite total error weighted by every polynomial in input length and
transfers this heuristic condition through a length-balanced dominated reduction. The source
bounds length by a power relation and domination by a polynomial factor; general polynomial
majorants allowing a constant at zero are used here. -/
@[expose] def IsDominatedReduction (f : List Bool → List Bool) (L K : List Bool → Bool)
    (μ ν : PMF (List Bool)) : Prop :=
  Nonempty (PolyTimeComputable f) ∧ (∀ x, L x = K (f x)) ∧ ∃ b d : Polynomial ℝ≥0,
    (∀ x, (x.length : ℝ≥0) ≤ b.eval ((f x).length : ℝ≥0)) ∧
    ∀ y, (μ.map f) y ≤ ν y * ↑(d.eval (y.length : ℝ≥0))

private theorem sum_map {α β : Type*} (μ : PMF α) (f : α → β) (v : β → ℝ≥0∞) :
    (∑' x, μ x * v (f x)) = ∑' y, (μ.map f) y * v y := by
  classical
  symm
  calc (∑' y, (μ.map f) y * v y) = ∑' y, ∑' x, if y = f x then μ x * v y else 0 := by
        apply tsum_congr
        intro y
        rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro x
        split_ifs <;> simp
    _ = ∑' x, ∑' y, if y = f x then μ x * v y else 0 := tsum_comm
    _ = _ := by simp

/-- **Quantitative transfer of weighted decision error.**
Let $f$ map finite binary words to finite binary words, let $L,K$ be binary language predicates,
and let $A$ be any Boolean decision rule on the target words. Suppose $L(x)=K(f(x))$ for all $x$.
For probability masses $\mu,\nu$ on the words, assume $|x|\le b(|f(x)|)$ and
$(f_*\mu)(y)\le\nu(y)d(|y|)$ pointwise, where the pushforward adds the masses of all preimages.
For every $p$, the $p$-weighted error of $A\circ f$ under $\mu$ is at most the
$d\cdot(p\circ b)$-weighted error of $A$ under $\nu$. All three polynomials have nonnegative
real coefficients. Weighted error sums mass times the length weight at each misclassified word.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definitions 15.6 and 15.10 and Theorem 15.11, pp. 274, 276–277,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text requires finite total error weighted by every polynomial in input length and
transfers this heuristic condition through a length-balanced dominated reduction. The explicit
product-composition majorant $d\cdot(p\circ b)$ for the two sums over complete fibers is
proved here. -/
theorem weightedError_comp_le {μ ν : PMF (List Bool)} {f : List Bool → List Bool}
    {L K : List Bool → Bool} (hcorrect : ∀ x, L x = K (f x)) {b d : Polynomial ℝ≥0}
    (hlen : ∀ x, (x.length : ℝ≥0) ≤ b.eval ((f x).length : ℝ≥0))
    (hdom : ∀ y, (μ.map f) y ≤ ν y * ↑(d.eval (y.length : ℝ≥0)))
    (A : List Bool → Bool) (p : Polynomial ℝ≥0) :
    weightedError μ L (A ∘ f) p ≤ weightedError ν K A (d * p.comp b) := by
  let v (y : Word) : ℝ≥0∞ := if A y = K y then 0 else ↑(p.eval (b.eval (y.length : ℝ≥0)))
  calc weightedError μ L (A ∘ f) p ≤ ∑' x, μ x * v (f x) := by
        apply tsum_le_tsum
        intro x
        by_cases he : A (f x) = K (f x)
        · simp [hcorrect, he, v]
        · simp only [Function.comp_apply, hcorrect, he, ↓reduceIte, v]
          exact mul_le_mul_right (ENNReal.coe_le_coe.mpr (p.monotone_eval (hlen x))) _
    _ = ∑' y, (μ.map f) y * v y := sum_map μ f v
    _ ≤ weightedError ν K A (d * p.comp b) := by
        apply tsum_le_tsum
        intro y
        by_cases he : A y = K y
        · simp [v, he]
        · simp only [v, he, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_comp, ENNReal.coe_mul]
          rw [← mul_assoc]
          exact mul_le_mul_left (hdom y) _

/-- **Heuristic polynomial time transfers to the source of a dominated reduction.**
Consider binary languages $L,K$ with probability masses $\mu,\nu$ on all finite bitstrings.
Suppose a deterministic polynomial-time single-tape transducer $f$ preserves membership, with
$|x|\le b(|f(x)|)$ and $(f_*\mu)(y)\le \nu(y)d(|y|)$ for nonnegative-coefficient polynomials
$b,d$. If $K$ has a worst-case polynomial-time single-tape decision algorithm whose errors have
finite $p$-weighted mass under $\nu$ for every nonnegative-coefficient polynomial $p$, then $L$
has such an algorithm under $\mu$. A weight is evaluated at word length, and the tape model
reads the first output bit as the answer (false for empty output).

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definitions 15.6 and 15.10 and Theorem 15.11, pp. 274, 276–277,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text requires finite total error weighted by every polynomial in input length and
transfers this heuristic condition through a length-balanced dominated reduction. Transfer for
this concrete machine model and these polynomial majorants, including length zero, is proved
here. -/
theorem IsDominatedReduction.heuristicPolyTime {f : List Bool → List Bool}
    {L K : List Bool → Bool} {μ ν : PMF (List Bool)} (hr : IsDominatedReduction f L K μ ν)
    (ht : HeuristicPolyTime K ν) : HeuristicPolyTime L μ := by
  obtain ⟨⟨hf⟩, hc, b, d, hb, hd⟩ := hr
  obtain ⟨g, ⟨hg⟩, good⟩ := ht
  refine ⟨g ∘ f, ⟨hf.comp hg⟩, fun p => ?_⟩
  exact lt_of_le_of_lt (weightedError_comp_le hc hb hd (fun y => (g y).headD false) p)
    (good (d * p.comp b))

end Cslib.Complexity.Distributional
