# Truncated density for a one-class SVM

For a probability density $\rho$ with respect to Lebesgue measure on
$\mathbb R^d$, $d\ge 1$, and $\lambda>0$, the truncated density used for
the one-class SVM is the function

$$
\rho_\lambda(x)=\min\left\{\frac{\rho(x)}{2\lambda},1\right\},
\qquad x\in\mathbb R^d.
$$

## Depends on

- [Probability density function of a random variable](../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)

## Proof depends on

None.

## Sources

- R. Vert and J.-P. Vert, [*Consistency and Convergence Rates of One-Class SVMs and Related Algorithms*](https://jmlr.org/papers/volume7/vert06a/vert06a.pdf), Journal of Machine Learning Research 7 (2006), Theorem 8, equation (7), p. 823.
