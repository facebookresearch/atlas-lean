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


The boundary-fragment pages give the geometry and bracketing entropy of the lower-bound class, and the anchored deviation lemma supplies an empirical-process bound for the upper rate. For the upper bound, connect the source's two-sample argument to the labeled-sample setting: transfer the set brackets to the loss class, use the set margin condition to control the variance by the excess risk, and derive the rate by peeling while verifying the required sieve approximation bound. For the lower bound, construct the local-bump family, verify the margin and neighboring testing bounds, and apply Assouad's lemma. Explain why a singleton class cannot give the same lower bound.

## Depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Hölder boundary fragments](holder-boundary-fragments.md)

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Symmetric-difference volume of boundary fragments](boundary-fragment-symmetric-difference-volume.md)
- [Bracketing entropy of Hölder boundary fragments](holder-boundary-fragment-bracketing-entropy.md)
- [Anchored empirical-process deviation under bracketing entropy](smooth-discrimination-anchored-bracketing-deviation.md)

## Sources

- E. Mammen and A. B. Tsybakov, *Smooth discrimination analysis*, Annals of Statistics 27(6) (1999), main theorems on upper and lower bounds (Sections 2–3). <https://doi.org/10.1214/aos/1017939240>
