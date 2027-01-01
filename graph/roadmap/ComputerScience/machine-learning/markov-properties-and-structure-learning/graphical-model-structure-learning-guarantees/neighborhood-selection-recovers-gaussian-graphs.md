# Meinshausen-Buhlmann: lasso neighbourhood selection consistently recovers Gaussian graphs

Regressing each standardized Gaussian variable on all others with the lasso recovers every neighbourhood of the concentration graph with probability tending to one, under explicit growth, signal and neighbourhood-stability conditions.

**Theorem (Meinshausen–Bühlmann).** Let $X\sim N_{p(n)}(0,\Sigma(n))$ with vertex set $\Gamma(n)$ and concentration graph $E(n)$, $a,b$ adjacent iff $(\Sigma(n)^{-1})_{ab}\neq0$; write $\mathrm{ne}_a$ for the neighbourhood of $a$, $\theta^{a,A}$ for the coefficients of the best linear predictor of $X_a$ from $X_A$, $\pi_{ab}$ for partial correlations and $S_a(b)=\sum_{k\in\mathrm{ne}_a}\operatorname{sign}(\theta^{a,\mathrm{ne}_a}_k)\theta^{b,\mathrm{ne}_a}_k$. Assume: (1) $p(n)=O(n^\gamma)$ for some $\gamma>0$; (2) $\operatorname{Var}(X_a)=1$ and $\operatorname{Var}(X_a\mid X_{\Gamma(n)\setminus\{a\}})\ge v^2>0$ for all $a,n$; (3) $\max_a|\mathrm{ne}_a|=O(n^\kappa)$ with $0\le\kappa<1$; (4) $\|\theta^{a,\mathrm{ne}_b\setminus\{a\}}\|_1\le\vartheta<\infty$ for all neighbouring $a,b$; (5) $|\pi_{ab}|\ge\delta n^{-(1-\xi)/2}$ for all edges, with $\delta>0$ and $\xi>\kappa$; (6) neighbourhood stability: $|S_a(b)|<\delta'<1$ for all non-adjacent $a\ne b$. For $n$ i.i.d. samples let $\hat{\mathrm{ne}}^\lambda_a$ be the support of the lasso regression of $X_a$ on $X_{\Gamma(n)\setminus\{a\}}$ with loss $n^{-1}$ times the residual sum of squares, penalty $\lambda\|\theta\|_1$ and $\lambda=\lambda_n\sim d\,n^{-(1-\varepsilon)/2}$, $d>0$, $\kappa<\varepsilon<\min(\xi,1)$. Then for some $c>0$, for every $a$,

$$
P\big(\hat{\mathrm{ne}}^{\lambda_n}_a=\mathrm{ne}_a\big)=1-O\big(\exp(-cn^\varepsilon)\big),
$$

and the estimated edge set obtained by combining neighbourhoods equals $E(n)$ with probability $1-O(\exp(-cn^\varepsilon))$.

## Expansion

The lasso solution for each node is compared with the oracle regression on the true neighbourhood: neighbourhood stability prevents false inclusions and the partial-correlation lower bound prevents false exclusions, using exponential Gaussian tail bounds for the relevant empirical inner products, which survive the union over the polynomially many nodes. A good expansion adds pages for nodewise regression in Gaussian graphs, the stability quantity $S_a(b)$, and the exponential tail bounds used in the union argument.

## Depends on

- [Pairwise Markov property of Gaussian vectors](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/cond-indep-fun-iff-inv-apply-eq-zero.md)
- [Partial correlation from the precision matrix](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/partial-correlation-eq.md)

## Proof depends on

- [Pairwise Markov property of Gaussian vectors](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/cond-indep-fun-iff-inv-apply-eq-zero.md)
- [Partial correlation from the precision matrix](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/partial-correlation-eq.md)

## Sources

- N. Meinshausen, P. Bühlmann, *High-dimensional graphs and variable selection with the Lasso*, The Annals of Statistics 34(3):1436-1462, 2006 (numbering as in arXiv:math/0608017v1). Assumptions 1-6, Theorems 1-2 and Corollary 1. <https://doi.org/10.1214/009053606000000281>
