# Mammen-Tsybakov minimax rates for smooth discrimination analysis

For Bayes decision sets in classes of bounded entropy with a margin exponent, empirical risk minimization over a sieve attains rates between $n^{-1/2}$ and $n^{-1}$, minimax optimal over boundary-fragment classes.

**Theorem (Mammen–Tsybakov).** Let $(X,Y)\in\mathcal X\times\{0,1\}$ and let $G^*=\{x:\eta(x)>1/2\}$ be the Bayes decision set. Suppose $G^*$ lies in a class $\mathcal G$ of sets whose bracketing entropy in $L^1(P_X)$ satisfies $\log N_{[\,]}(\varepsilon,\mathcal G)\le A\varepsilon^{-\rho}$ for some $0<\rho<1$, and that the margin condition $P_X(G\,\triangle\,G^*)^{\kappa}\le c\,(L(G)-L(G^*))$ holds for all $G\in\mathcal G$ with some $\kappa\ge1$. Then:

1. (upper bound) a suitable empirical risk minimizer $\hat G_n$ over a sieve of $\mathcal G$ satisfies

$$
\mathbb E\,L(\hat G_n)-L^*\le C\,n^{-\kappa/(2\kappa+\rho-1)};
$$

2. (lower bound) for the nontrivial classes treated in the source — distributions whose Bayes sets are boundary fragments with Hölder boundary of smoothness $\gamma$ in $\mathbb R^d$, so $\rho=(d-1)/\gamma$, and which satisfy the margin condition with exponent $\kappa$ — no estimator achieves a faster rate uniformly over the class.

At $\kappa=1$ the exponent equals $1/(1+\rho)$, which approaches $1$ only as $\rho\to0$; as $\kappa\to\infty$ it approaches $1/2$.

## Expansion

State the bracketing-entropy condition and the margin condition in set form. Prove a ratio-type uniform deviation inequality for empirical excess risks indexed by $\mathcal G$, using the margin condition to relate variance to excess risk, and derive the upper rate by a peeling argument. For the lower bound, build a packing of boundary fragments by local bumps of the boundary function, with posteriors chosen to satisfy the margin condition, and apply an Assouad-type argument. A singleton class shows that the lower bound needs such a rich class.

## Depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Sources

- E. Mammen and A. B. Tsybakov, *Smooth discrimination analysis*, Annals of Statistics 27(6) (1999), main theorems on upper and lower bounds (Sections 2–3). <https://doi.org/10.1214/aos/1017939240>
