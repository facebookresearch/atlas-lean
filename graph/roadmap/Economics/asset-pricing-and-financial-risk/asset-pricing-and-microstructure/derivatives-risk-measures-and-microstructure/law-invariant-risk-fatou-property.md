# Law-invariant convex risk measures have the Fatou property

On an atomless standard probability space, every law-invariant convex risk measure on bounded positions is automatically lower semicontinuous along bounded almost sure convergence, and so admits a dual representation by absolutely continuous measures.

**Setting.** Let $(\Omega,\mathcal{F},\mathbb{P})$ be an atomless standard probability space and $\rho:L^\infty\to\mathbb{R}$ a convex risk measure: monotone ($X\le Y$ implies $\rho(X)\ge\rho(Y)$), cash invariant ($\rho(X+m)=\rho(X)-m$ for $m\in\mathbb{R}$) and convex. Assume $\rho$ is law invariant: $\rho(X)=\rho(Y)$ whenever $X$ and $Y$ have the same law under $\mathbb{P}$.

**Theorem (Jouini, Schachermayer and Touzi 2006).** The risk measure $\rho$ has the Fatou property: if $\sup_n\|X_n\|_\infty<\infty$ and $X_n\to X$ almost surely, then

$$
\rho(X)\le\liminf_{n\to\infty}\rho(X_n).
$$

Consequently, by Delbaen's representation theorem,

$$
\rho(X)=\sup_{\mathbb{Q}\ll\mathbb{P}}\Big(\mathbb{E}_{\mathbb{Q}}[-X]-\alpha(\mathbb{Q})\Big),\qquad \alpha(\mathbb{Q})=\sup_{Y\in L^\infty}\big(\mathbb{E}_{\mathbb{Q}}[-Y]-\rho(Y)\big).
$$

Expected shortfall at any level is an example.

## Expansion

- Reduce the Fatou property to weak-star closedness of the acceptance set $\{X:\rho(X)\le0\}$ in $L^\infty$.
- Using law invariance, convexity and measure-preserving rearrangements of the atomless space, show $\rho(\mathbb{E}[X\mid\mathcal{G}])\le\rho(X)$ for finite sub-sigma-algebras $\mathcal{G}$.
- Approximate weak-star limits by conditional expectations on finite partitions to show the acceptance set is closed.

## Depends on

- [Expected shortfall at level alpha](expected-shortfall-at-level.md)

## Proof depends on

None.

## Sources

- [E. Jouini, W. Schachermayer and N. Touzi, Law invariant risk measures have the Fatou property, Advances in Mathematical Economics 9 (2006), 49-71](https://doi.org/10.1007/4-431-34342-3_4)
- F. Delbaen, Coherent risk measures on general probability spaces, in Advances in Finance and Stochastics, Springer, 2002, 1-37 (representation under the Fatou property).
