# Robust representation of convex risk measures under the Fatou property

Let $(\Omega,\mathcal{F},P)$ be a probability space and write $L^\infty=L^\infty(\Omega,\mathcal{F},P)$. A convex risk measure on $L^\infty$ is a map $\rho\colon L^\infty\to\mathbb{R}$ that is monotone, cash invariant and convex; its acceptance set is $\mathcal{A}_\rho=\{X\in L^\infty:\rho(X)\le 0\}$. Let $\mathcal{M}_1(P)$ be the set of probability measures $Q$ on $(\Omega,\mathcal{F})$ with $Q\ll P$, and let $\alpha_{\min}(Q)=\sup_{X\in\mathcal{A}_\rho}E_Q[-X]$ for $Q\in\mathcal{M}_1(P)$. The risk measure $\rho$ has the Fatou property if $\rho(X)\le\liminf_n\rho(X_n)$ whenever $(X_n)$ is a sequence bounded in $L^\infty$ that converges to $X$ almost surely, and it is continuous from above if $X_n\downarrow X$ almost surely implies $\rho(X_n)\uparrow\rho(X)$.

**Theorem (Föllmer and Schied).** For a convex risk measure $\rho$ on $L^\infty$ the following are equivalent:

1. $\rho$ has the Fatou property;
2. $\rho$ is continuous from above;
3. the acceptance set $\mathcal{A}_\rho$ is closed in the weak* topology $\sigma(L^\infty,L^1)$;
4. $\rho$ is represented by probability measures absolutely continuous with respect to $P$:

    $$
    \rho(X)=\sup_{Q\in\mathcal{M}_1(P)}\bigl(E_Q[-X]-\alpha_{\min}(Q)\bigr),\qquad X\in L^\infty.
    $$

Frittelli and Rosazza Gianin obtained the same dual form for convex risk measures that are lower semicontinuous, through the Fenchel–Moreau theorem.

## Depends on

- [Monetary and convex risk measures](monetary-and-convex-risk-measures.md)
- [Acceptance sets of monetary risk measures](acceptance-sets-of-monetary-risk-measures.md)

## Proof depends on

- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)
- [Krein–Smulian theorem](../../../../Analysis/banach-spaces/duality-and-weak-topologies/krein-smulian.md)

## Proof route

Condition 4 implies condition 1 because each map $X\mapsto E_Q[-X]$ is continuous along bounded almost surely convergent sequences, by dominated convergence, and a supremum of such maps is lower semicontinuous along them. Conditions 1 and 2 are equivalent: if $X_n\downarrow X$, then $\rho(X_n)$ increases and is bounded by $\rho(X)$, so the Fatou property gives continuity from above; conversely, for a bounded sequence $X_n\to X$ almost surely, $Y_n=\sup_{m\ge n}X_m$ decreases to $X$ and $\rho(X_n)\ge\rho(Y_n)$. For condition 3, by the Krein–Smulian theorem it suffices that each set $\mathcal{A}_\rho\cap\{\|X\|_\infty\le r\}$ is weak* closed. This set is convex, and it is closed in $L^1$ by the Fatou property, since an $L^1$-convergent sequence has an almost surely convergent subsequence; by Hahn–Banach separation it is then closed for $\sigma(L^1,L^\infty)$, hence weak* closed in $L^\infty$. For condition 4, given $X$ and $m\lt\rho(X)$, the position $X+m$ lies outside the weak* closed convex set $\mathcal{A}_\rho$; separating a convex weak* open neighbourhood of $X+m$ from $\mathcal{A}_\rho$ gives a weak* continuous linear functional, that is, an element of $L^1(P)$. As in the finitely additive case, monotonicity makes it of one sign and normalization turns it into a density $dQ/dP$ with $E_Q[-X]-\alpha_{\min}(Q)\gt m$; cash invariance gives the reverse inequality.

## Sources

- Hans Föllmer and Alexander Schied, "Convex measures of risk and trading constraints", *Finance and Stochastics* 6(4):429–447, 2002, [doi:10.1007/s007800200072](https://doi.org/10.1007/s007800200072).
- Marco Frittelli and Emanuela Rosazza Gianin, "Putting order in risk measures", *Journal of Banking & Finance* 26(7):1473–1486, 2002, [doi:10.1016/s0378-4266(02)00270-4](https://doi.org/10.1016/s0378-4266(02)00270-4).
- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 4th ed., de Gruyter, 2016, [doi:10.1515/9783110463453](https://doi.org/10.1515/9783110463453), Chapter 4 (dual representation of convex risk measures with the Fatou property).
