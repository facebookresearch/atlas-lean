# Weak gradients of the positive and negative parts

Let $\Omega\subseteq\mathbb R^n$ be open and $1\le p<\infty$. For a real $u\in W^{1,p}(\Omega)$, define $u^+=\max(u,0)$ and $u^-=\max(-u,0)$, so both parts are nonnegative. The functions $u^+$, $u^-$ and $|u|$ belong to $W^{1,p}(\Omega)$. Their weak gradients, up to sets of Lebesgue measure zero, are

$$
\nabla u^+=\mathbf 1_{\{u>0\}}\nabla u,\qquad
\nabla u^-=-\mathbf 1_{\{u<0\}}\nabla u,\qquad
\nabla|u|=(\mathbf 1_{\{u>0\}}-\mathbf 1_{\{u<0\}})\nabla u.
$$

Here $\mathbf 1_A$ equals one on $A$ and zero outside it. Also $\nabla u=0$ almost everywhere on $\{u=0\}$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): use real functions with first weak derivatives in $L^p$ on the given open set.
- [Weak partial derivative on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md): the gradient consists of the weak first partial derivatives.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): gradient identities disregard Lebesgue-null exceptional sets.

## Proof depends on

- [Chain rule for Sobolev compositions](chain-rule-for-sobolev-compositions.md): apply the weak chain rule to the $C^1$ approximation $F_\varepsilon(t)=\sqrt{t^2+\varepsilon^2}-\varepsilon$ for $t\ge0$ and zero otherwise.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the derivatives of the approximants are bounded by one and converge to $\mathbf 1_{(0,\infty)}$; pass to the limit against a compactly supported test.
- [The full derivative of a distribution](../../../distributions/distributional-derivatives/exists-fderiv-distribution.md): use $u^-=(-u)^+$, $|u|=u^++u^-$ and $u=u^+-u^-$ to obtain the remaining formulas, including the zero-set identity.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=32), Department of Mathematics, Aalto University, 2026, §2.2, Theorem 2.3 and proof, printed pp. 29–30, and Remarks 2.4(1), p. 31.
- Pinned Mathlib: [the classical derivative of an absolute-value composition away from zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Abs.lean#L110 "HasFDerivAt.abs") assumes pointwise differentiability and a nonzero value.
