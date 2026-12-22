# Chain rule for Sobolev compositions

Let $\Omega\subseteq\mathbb R^n$ be open and $1\le p<\infty$. Suppose $u\in W^{1,p}(\Omega)$ is real-valued and $F:\mathbb R\to\mathbb R$ is continuously differentiable, with $F(0)=0$ and $F'\in L^\infty(\mathbb R)$. Then $F\circ u\in W^{1,p}(\Omega)$. In each coordinate its weak derivative is

$$
D_j(F\circ u)=F'(u)D_j u\quad\text{almost everywhere in }\Omega,\qquad 1\le j\le n.
$$

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): use real functions with first weak derivatives in $L^p$ on the given open set.
- [Weak partial derivative on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md): the gradient consists of the weak first partial derivatives.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): gradient identities disregard Lebesgue-null exceptional sets.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the outer function has a continuous ordinary first derivative on the real line.
- [Essential supremum of a function](../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md): the essential supremum of $|F'|$ is finite.

## Proof depends on

- [Meyers–Serrin theorem (H = W)](../meyers-serrin-density-theorem.md): approximate $u$ in the full Sobolev norm by smooth functions on the open set.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): the bound on $F'$ makes $F$ Lipschitz, and $F(0)=0$ then bounds $|F(u)|$ by a constant times $|u|$.
- [The chain rule for gradients](../../../real-functions/multivariable-calculus/gradient/gradient-comp.md): apply the classical chain rule to each smooth inner approximant before integrating against a test function.
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): compact support places all integrals for the weak derivative inside the domain.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): for $p>1$ the conjugate exponent controls the products against the test function or its derivative.
- [Hölder's inequality with an essentially bounded factor](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md): at $p=1$ those test factors are bounded.
- [Convergence in probability via subsequential a.s. convergence](../../../../Probability/convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md): on the finite-measure support of a fixed test, convergence in measure allows extraction of an almost everywhere convergent subsequence.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): continuity and boundedness of $F'$ allow passage to the limit in the gradient factor along that subsequence.

## Expansion

- Prove that for an open set $\Omega\subseteq\mathbb R^n$, a continuously differentiable function $v$ on $\Omega$ and a smooth compactly supported function $\varphi$ on $\Omega$, $\int_\Omega v\,D_j\varphi\,dx=-\int_\Omega D_jv\,\varphi\,dx$ for $j=1,\dots,n$ (used without proof in Kinnunen, 2026, §2.1, proof of Lemma 2.1, p. 28).

## Sources

- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=29), Department of Mathematics, Aalto University, 2026, §2.1, Lemma 2.1 and proof, printed pp. 26–28.
- Pinned Mathlib: [norm convergence implies convergence in measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L458 "MeasureTheory.tendstoInMeasure_of_tendsto_Lp"), [extraction of an almost everywhere convergent subsequence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L270 "MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae") and [integration by parts for scalar functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean#L226 "integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable") are inputs to the limit argument.
