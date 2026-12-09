# Smooth approximation of continuous functions

Let $E$ be a finite-dimensional real normed vector space, let $F$ be a real normed vector space, let $I$ be a model with corners on $E$, and let $M$ be a smooth ($C^\infty$) manifold modelled on $I$ that is Hausdorff and $\sigma$-compact. Let $n\in\mathbb{N}\cup\{\infty\}$. Every continuous map $f:M\to F$ can be approximated by a $C^n$ map $g:M\to F$ to within any continuous positive error $\varepsilon(x)$ at every point, with $g$ vanishing wherever $f$ vanishes.

## Idea

Near each point $x$ the constant function with value $f(x)$ is within $\varepsilon$ of $f$, because $f$ and $\varepsilon$ are continuous. A smooth partition of unity, which exists on Hausdorff $\sigma$-compact manifolds, glues these local constants into a smooth function. The set of allowed values at each point is convex (a ball intersected with the condition "equal to $0$ if $f(x)=0$"), so the glued average still lies in it.

For example $x\mapsto|x|$ on $\mathbb{R}$ can be replaced by a smooth function within $\varepsilon$ of it everywhere. The variable error $\varepsilon(x)$ matters on noncompact manifolds, where it can force the approximation to become better and better at infinity. Results of this kind are the first step in many smoothing arguments, for instance smoothing continuous maps between manifolds or showing that continuous homotopy classes contain smooth maps.

## Statements

- [Smooth approximation of continuous maps](smooth-approximation-of-continuous-maps.md) — the main statement.

## Sources

- Mathlib, [`Continuous.exists_contMDiff_approx`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/SmoothApprox.lean#L103 "Continuous.exists_contMDiff_approx").
