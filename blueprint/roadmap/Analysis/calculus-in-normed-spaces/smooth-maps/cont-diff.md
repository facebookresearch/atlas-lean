# C^n maps between normed spaces

Let 𝕜 be a nontrivially normed field, E and F normed 𝕜-vector spaces, and
f: E → F. For n ∈ ℕ∞ω, **ContDiff 𝕜 n f** is continuous differentiability to
order n on the whole space E, with the analytic convention at n = ω.

For n ∈ ℕ∞ (a natural order or ∞), the definition requires a field of formal
multilinear derivative maps p: E → FormalMultilinearSeries 𝕜 E F with
HasFTaylorSeriesUpTo n f p. Precisely, p(x)(0), identified with an element of F,
is f(x); for each natural m < n, the map x ↦ p(x)(m) has Fréchet derivative
(p(x)(m+1)).curryLeft at x; and each map x ↦ p(x)(m) with m ≤ n is continuous.
Order zero is continuity, and order ∞ requires every finite order of continuous
differentiability. The maps p(x)(m) are unnormalized derivatives, not the
coefficients divided by m! of a convergent power series.

For n = ω, the definition instead requires

$$
\exists p:\ E\to\operatorname{FormalMultilinearSeries}_{\mathbb k}(E,F),\quad
 \operatorname{HasFTaylorSeriesUpTo}(\omega,f,p)
 \ \land\ \forall j\in\mathbb N:\quad
 \operatorname{AnalyticOnNhd}_{\mathbb k}(x\mapsto p(x)(j),E).
$$

Thus the analytic branch includes analyticity of every Taylor-coefficient map,
not merely smoothness. No completeness or finite-dimensionality assumption is
part of ContDiff itself. The whole-space predicate is distinct from
ContDiffOn 𝕜 n f s, which specifies regularity on a set s.

## Sources

- Mathlib v4.36.0, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
  [ContDiff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Defs.lean#L1067 "ContDiff"),
  in Mathlib.Analysis.Calculus.ContDiff.Defs, including the separate ∞ and ω
  branches of its definition.
