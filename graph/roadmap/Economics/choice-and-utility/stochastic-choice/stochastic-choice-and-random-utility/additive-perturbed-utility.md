# Additive perturbed utility

An additive perturbed utility rule chooses, on each menu, the probability vector that maximizes expected utility minus a separable convex cost of randomization; logit is the case of an entropy cost.

**Setting.** $X$ is finite and menus are nonempty subsets $A\subseteq X$. Fix $u:X\to\mathbb{R}$ and a cost $c:[0,1]\to\mathbb{R}\cup\{+\infty\}$ that is strictly convex, finite and continuously differentiable on $(0,1]$, with $\lim_{q\downarrow 0}c'(q)=-\infty$.

**Definition (Additive perturbed utility).** A random choice rule $\rho$ has an additive perturbed utility (APU) representation $(u,c)$ if for every menu $A$

$$
\rho(\cdot,A)=\arg\max_{q\in\Delta(A)}\ \sum_{x\in A}\bigl(q(x)u(x)-c(q(x))\bigr).
$$

**Conventions.** Strict convexity makes the maximizer unique, and steepness at zero makes it interior, so $\rho(x,A)>0$ for $x\in A$. The first-order condition is $u(x)-c'(\rho(x,A))=\lambda_A$ for all $x\in A$. With $c(q)=\eta\,q\ln q$, $\eta>0$, $0\ln 0=0$, one obtains the logit rule

$$
\rho(x,A)=\frac{e^{u(x)/\eta}}{\sum_{y\in A}e^{u(y)/\eta}} .
$$

## Depends on

- [Random choice rule](random-choice-rule.md)

## Proof depends on

None.

## Sources

- [Stochastic Choice and Revealed Perturbed Utility](https://doi.org/10.3982/ecta12660) — Fudenberg, D., Iijima, R. and Strzalecki, T. (2015), Econometrica 83, 2371–2409.
