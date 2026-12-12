# Föllmer–Schied Convex Risk Measure Dual Representation

Let $(\Omega,\mathcal{F})$ be a measurable space and let $\mathcal{X}$ be the space of bounded measurable functions $X\colon\Omega\to\mathbb{R}$ with the supremum norm. A map $\rho\colon\mathcal{X}\to\mathbb{R}$ is a convex risk measure if it is monotone ($X\le Y$ implies $\rho(X)\ge\rho(Y)$), cash invariant ($\rho(X+m)=\rho(X)-m$ for every $m\in\mathbb{R}$) and convex. Its acceptance set is $\mathcal{A}_\rho=\{X\in\mathcal{X}:\rho(X)\le 0\}$.

**Theorem (finitely additive representation).** Let $\mathcal{M}_{1,f}$ be the set of finitely additive set functions $Q\colon\mathcal{F}\to[0,1]$ with $Q(\Omega)=1$. Every convex risk measure $\rho$ on $\mathcal{X}$ satisfies

$$
\rho(X)=\max_{Q\in\mathcal{M}_{1,f}}\bigl(E_Q[-X]-\alpha_{\min}(Q)\bigr),\qquad X\in\mathcal{X},
$$

where the minimal penalty function is

$$
\alpha_{\min}(Q)=\sup_{X\in\mathcal{A}_\rho}E_Q[-X].
$$

Moreover, if $\alpha\colon\mathcal{M}_{1,f}\to\mathbb{R}\cup\{+\infty\}$ is any function such that $\rho(X)=\sup_{Q}\bigl(E_Q[-X]-\alpha(Q)\bigr)$ for all $X$, then $\alpha\ge\alpha_{\min}$.

**Theorem (representation on $L^\infty(P)$).** Let $P$ be a probability measure on $(\Omega,\mathcal{F})$, let $\mathcal{M}_1(P)$ be the set of probability measures $Q$ on $(\Omega,\mathcal{F})$ with $Q\ll P$, and let $\rho$ be a convex risk measure on $L^\infty(\Omega,\mathcal{F},P)$. The following are equivalent:

- $\rho$ has the Fatou property: $\rho(X)\le\liminf_n\rho(X_n)$ whenever $(X_n)$ is bounded in $L^\infty$ and $X_n\to X$ almost surely;

- $\rho$ is continuous from above: $X_n\downarrow X$ almost surely implies $\rho(X_n)\uparrow\rho(X)$;

- the acceptance set $\mathcal{A}_\rho$ is weak* closed in $L^\infty(\Omega,\mathcal{F},P)$;

- $\rho$ is represented by probability measures absolutely continuous with respect to $P$:

    $$
    \rho(X)=\sup_{Q\in\mathcal{M}_1(P)}\bigl(E_Q[-X]-\alpha_{\min}(Q)\bigr),\qquad X\in L^\infty(\Omega,\mathcal{F},P).
    $$

Föllmer and Schied proved these representations for convex risk measures; Frittelli and Rosazza Gianin obtained the same dual form for convex, lower semicontinuous risk measures through the Fenchel–Moreau theorem.

## Depends on

- [Monetary and Convex Risk Measures](monetary-and-convex-risk-measures.md)
- [Acceptance Sets of Monetary Risk Measures](acceptance-sets-of-monetary-risk-measures.md)

## Proof depends on

- [Monetary and Convex Risk Measures](monetary-and-convex-risk-measures.md)
- [Acceptance Sets of Monetary Risk Measures](acceptance-sets-of-monetary-risk-measures.md)
- [Hahn–Banach Extension Dominated by a Sublinear Functional](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-real-sublinear.md)

## Proof route

Cash invariance gives $X+\rho(X)\in\mathcal{A}_\rho$, so $\alpha_{\min}(Q)\ge E_Q[-X]-\rho(X)$ for every $Q$, which is the inequality $\ge$ in the representation. For the reverse inequality, fix $X$ and $m<\rho(X)$; then $X+m$ lies outside the convex set $\mathcal{A}_\rho$, which has nonempty interior in $\mathcal{X}$. A Hahn–Banach separation yields a continuous linear functional on $\mathcal{X}$, that is, a bounded finitely additive signed set function. Monotonicity forces it to be nonnegative and cash invariance allows it to be normalized to an element $Q\in\mathcal{M}_{1,f}$ with $E_Q[-X]-\alpha_{\min}(Q)\ge\rho(X)$ up to the separation margin, and a weak* compactness argument on $\mathcal{M}_{1,f}$ shows the supremum is attained. Minimality of $\alpha_{\min}$ follows from $\alpha(Q)\ge E_Q[-X]-\rho(X)\ge E_Q[-X]$ for $X\in\mathcal{A}_\rho$. On $L^\infty(P)$, the Fatou property is equivalent to weak* closedness of $\mathcal{A}_\rho$ by the Krein–Šmulian theorem, a standard result of functional analysis; separating in the weak* topology then produces functionals given by elements of $L^1(P)$, that is, measures $Q\in\mathcal{M}_1(P)$.

## Sources

- Hans Föllmer and Alexander Schied, "Convex measures of risk and trading constraints", *Finance and Stochastics* 6(4):429–447, 2002, [doi:10.1007/s007800200072](https://doi.org/10.1007/s007800200072).
- Marco Frittelli and Emanuela Rosazza Gianin, "Putting order in risk measures", *Journal of Banking & Finance* 26(7):1473–1486, 2002, [doi:10.1016/s0378-4266(02)00270-4](https://doi.org/10.1016/s0378-4266(02)00270-4).
- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 4th ed., de Gruyter, 2016, [doi:10.1515/9783110463453](https://doi.org/10.1515/9783110463453). Theorems 4.16 and 4.33.
