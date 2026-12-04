# Derivative of a compactly supported parameter integral

Let k=R or C, let H be a normed k-space and E a normed k-space with its underlying real normed-space structure. Let alpha carry a topology, a sigma-algebra containing its open sets and a measure mu. Let x0 in H and u be a neighborhood of x0. Let K be compact and S a measurable subset of K with mu(S)<infinity. Suppose f:H×alpha→E is jointly continuous on u×K, every f(·,a) for a in K is k-differentiable within u, and (x,a)↦D_x f(x,a) is continuous on u×K. Then x↦integral_S f(x,a) dmu(a) has Frechet derivative at x0 equal to integral_S D_x f(x0,a) dmu(a). The native Bochner integrals use the documented zero convention for an incomplete target; completeness of E is not a native hypothesis.

## Sources

- Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ParametricIntegral.lean), full RCLike/real and k-normed standing variables, lines75–84; exact neighborhood, compact, measurable finite-set and derivative hypotheses plus complete proof, lines266–307.
