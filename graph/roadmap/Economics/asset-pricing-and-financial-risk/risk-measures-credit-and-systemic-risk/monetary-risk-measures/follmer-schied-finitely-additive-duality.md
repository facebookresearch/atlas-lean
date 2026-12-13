# Finitely additive representation of convex risk measures

Let $(\Omega,\mathcal{F})$ be a measurable space and let $\mathcal{X}$ be the space of bounded measurable functions $X\colon\Omega\to\mathbb{R}$ with the supremum norm. A map $\rho\colon\mathcal{X}\to\mathbb{R}$ is a convex risk measure if it is monotone ($X\le Y$ implies $\rho(X)\ge\rho(Y)$), cash invariant ($\rho(X+m)=\rho(X)-m$ for every $m\in\mathbb{R}$) and convex. Its acceptance set is $\mathcal{A}_\rho=\{X\in\mathcal{X}:\rho(X)\le 0\}$. Let $\mathcal{M}_{1,f}$ be the set of finitely additive set functions $Q\colon\mathcal{F}\to[0,1]$ with $Q(\Omega)=1$, and write $E_Q[X]$ for the integral of $X\in\mathcal{X}$ with respect to $Q\in\mathcal{M}_{1,f}$. The minimal penalty function of $\rho$ is

$$
\alpha_{\min}(Q)=\sup_{X\in\mathcal{A}_\rho}E_Q[-X],\qquad Q\in\mathcal{M}_{1,f}.
$$

**Theorem (Föllmer and Schied).** Every convex risk measure $\rho$ on $\mathcal{X}$ satisfies

$$
\rho(X)=\max_{Q\in\mathcal{M}_{1,f}}\bigl(E_Q[-X]-\alpha_{\min}(Q)\bigr),\qquad X\in\mathcal{X},
$$

and the maximum is attained for every $X$. Moreover, if $\alpha\colon\mathcal{M}_{1,f}\to\mathbb{R}\cup\{+\infty\}$ is any function such that $\rho(X)=\sup_{Q\in\mathcal{M}_{1,f}}\bigl(E_Q[-X]-\alpha(Q)\bigr)$ for every $X\in\mathcal{X}$, then $\alpha\ge\alpha_{\min}$.

## Depends on

- [Monetary and convex risk measures](monetary-and-convex-risk-measures.md)
- [Acceptance sets of monetary risk measures](acceptance-sets-of-monetary-risk-measures.md)

## Proof depends on

- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Proof route

Cash invariance gives $X+\rho(X)\in\mathcal{A}_\rho$, so $\alpha_{\min}(Q)\ge E_Q[-X]-\rho(X)$ for every $Q$, which is the inequality $\ge$ in the representation. For the reverse inequality fix $X$. Monotonicity and cash invariance make $\rho$ Lipschitz for the supremum norm, so $\mathcal{B}=\{Y\in\mathcal{X}:\rho(Y)<\rho(X)\}$ is a nonempty open convex set that does not contain $X$. Separating $\mathcal{B}$ from $\{X\}$ gives a nonzero continuous linear functional on $\mathcal{X}$, that is, integration against a bounded finitely additive signed set function. Since $\mathcal{B}+Z\subseteq\mathcal{B}$ for every $Z\ge 0$, the functional has a fixed sign on nonnegative functions, so after normalization it is $E_Q$ for some $Q\in\mathcal{M}_{1,f}$ with $E_Q[-Y]\lt E_Q[-X]$ for all $Y\in\mathcal{B}$. For $Z\in\mathcal{A}_\rho$ and $\varepsilon>0$ the position $Z-\rho(X)+\varepsilon$ lies in $\mathcal{B}$, which gives $\alpha_{\min}(Q)\le E_Q[-X]-\rho(X)$; so $Q$ attains the maximum, and no compactness argument is needed. Minimality: if $\alpha$ represents $\rho$, then $\alpha(Q)\ge E_Q[-X]-\rho(X)\ge E_Q[-X]$ for every $X\in\mathcal{A}_\rho$, and taking the supremum over $X$ gives $\alpha(Q)\ge\alpha_{\min}(Q)$.

## Sources

- Hans Föllmer and Alexander Schied, "Convex measures of risk and trading constraints", *Finance and Stochastics* 6(4):429–447, 2002, [doi:10.1007/s007800200072](https://doi.org/10.1007/s007800200072).
- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 4th ed., de Gruyter, 2016, [doi:10.1515/9783110463453](https://doi.org/10.1515/9783110463453), Chapter 4 (dual representation of convex risk measures by finitely additive set functions).
