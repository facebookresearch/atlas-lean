# Optimal capital allocation under a quadratic deviation

Let $X_1, \dots, X_n$ be the losses of $n$ business units of a firm with aggregate loss $S = X_1 + \dots + X_n$ and aggregate capital $K > 0$. The optimal capital allocation problem chooses $K_1, \dots, K_n$ with $\sum_j K_j = K$ to minimize $\sum_{j=1}^n v_j\,$ $\mathbb E\bigl[\zeta_j\, D\bigl((X_j - K_j)/v_j\bigr)\bigr]$, where the weights $v_j \ge 0$ sum to $1$, the $\zeta_j \ge 0$ are random variables with $\mathbb E[\zeta_j] = 1$ (they reweight scenarios), and $D \ge 0$ measures deviation of a loss from its capital.

Take $D(x) = x^2$, assume every $v_j > 0$ and $\mathbb E[\zeta_j X_j^2] < \infty$. Then the problem

$$\min_{K_1, \dots, K_n} \sum_{j=1}^n \mathbb E\Bigl[\zeta_j\,\frac{(X_j - K_j)^2}{v_j}\Bigr] \quad\text{subject to}\quad \sum_{j=1}^n K_j = K$$

has the unique solution

$$K_i = \mathbb E[\zeta_i X_i] + v_i\Bigl(K - \sum_{j=1}^n \mathbb E[\zeta_j X_j]\Bigr), \qquad i = 1, \dots, n.$$

Each unit receives its $\zeta_i$-weighted expected loss plus the share $v_i$ of the aggregate capital in excess of the total weighted expected loss. Particular choices of $\zeta_i$ and $v_i$ give the covariance, conditional tail expectation and Esscher-type allocations as special cases.

## Depends on

- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md): the objective and the solution are weighted expectations.

## Proof depends on

- [Nearest points coincide with the convex projection](../../../../Analysis/hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/convex-projection-eq-of-is-nearest-point.md): after centring, the minimizer is the point of a hyperplane nearest the origin (proof of Theorem 1).

## Sources

- J. Dhaene, A. Tsanakas, E. A. Valdez and S. Vanduffel, "Optimal capital allocation principles", *Journal of Risk and Insurance* 79(1):1–28, 2012, <https://doi.org/10.1111/j.1539-6975.2011.01408.x>, problem (31) and Theorem 1 with (33)–(34). Read in the authors' accepted manuscript (City Research Online, dated April 20, 2010). Dividing by $v_j$ in (33) needs $v_j > 0$, and the proof's variance decomposition needs the second weighted moments to be finite.
