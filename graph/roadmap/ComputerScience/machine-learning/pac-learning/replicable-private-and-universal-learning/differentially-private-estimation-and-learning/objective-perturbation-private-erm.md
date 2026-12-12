# Output and objective perturbation for differentially private ERM

Adding noise calibrated to the sensitivity of a strongly regularized convex ERM minimizer, or a random linear term to its objective, yields $\varepsilon$-differentially private linear classifiers.

Let data $(x_i, y_i)$ satisfy $\|x_i\|_2 \le 1$ and $y_i \in \{-1,+1\}$, let $\ell$ be a convex loss of the margin $yf^\top x$, $\lambda > 0$, and $J(f) = \frac1n\sum_{i=1}^n\ell(y_if^\top x_i) + \frac\lambda2\|f\|_2^2$ on $\mathbb{R}^d$; neighboring datasets differ in one example.

**Theorem (Chaudhuri-Monteleoni-Sarwate).** Let $\varepsilon > 0$. (i) Output perturbation: if $\ell$ is convex and differentiable with $|\ell'| \le 1$, releasing $\arg\min J + b$ with $b$ drawn from the density proportional to $\exp(-\frac{n\lambda\varepsilon}{2}\|b\|_2)$ is $\varepsilon$-differentially private. (ii) Objective perturbation: if moreover $\ell$ is twice differentiable with $|\ell''| \le c$, let $\varepsilon' = \varepsilon - \log\big(1 + \frac{2c}{n\lambda} + \frac{c^2}{n^2\lambda^2}\big)$. If $\varepsilon' > 0$ set $\Delta = 0$; otherwise set $\Delta = \frac{c}{n(e^{\varepsilon/4} - 1)} - \lambda$ and $\varepsilon' = \varepsilon/2$. Releasing

$$
\hat f = \arg\min_{f \in \mathbb{R}^{d}}\Big( J(f) + \frac{1}{n}b^{\top}f + \frac{\Delta}{2}\|f\|_2^{2} \Big), \qquad b \sim \text{density} \propto \exp\big(-\tfrac{\varepsilon'}{2}\|b\|_2\big),
$$

is $\varepsilon$-differentially private. (iii) Under the additional distributional, sample-size and tuning conditions stated in the source, both mechanisms have generalization (excess-risk) guarantees, with objective perturbation having the better dependence for logistic regression and Huberized support vector machines; no uniform excess-risk rate is asserted here.

## Expansion

Output perturbation: the $\ell_2$-sensitivity of the regularized minimizer is at most $2/(n\lambda)$ by strong convexity and the bound on $\ell'$, so the high-dimensional Laplace-type mechanism gives privacy. Objective perturbation: for each output $\hat f$ the noise vector is uniquely determined by first-order optimality, $b = -n(\nabla J(\hat f) + \Delta\hat f)$, and the change of variables from $b$ to $\hat f$ has a Jacobian whose ratio across neighboring datasets is bounded using $|\ell''| \le c$, giving the $\log(1 + 2c/(n\lambda) + c^2/(n\lambda)^2)$ correction. A good expansion adds pages for sensitivity of strongly convex minimizers and the Jacobian change-of-variables argument.

## Depends on

- [Pure differential privacy for discrete mechanisms](../../../../cryptography/differential-privacy/is-dp.md)
- [Private ERM and DP-SCO setup](../../../../cryptography/privacy-accounting-lower-bounds-and-private-learning/private-convex-optimization-and-noisy-sgd/private-erm-and-sco.md)

## Proof depends on

- [The Laplace mechanism is differentially private](../../../../cryptography/laplace-and-exponential-mechanisms/laplace-mechanism-differentially-private.md)
- [Stability of regularized loss minimization](../../../generalization-bounds-and-concentration/stability-of-regularized-loss-minimization.md)
- [Private ERM and DP-SCO setup](../../../../cryptography/privacy-accounting-lower-bounds-and-private-learning/private-convex-optimization-and-noisy-sgd/private-erm-and-sco.md)

## Sources

- Kamalika Chaudhuri, Claire Monteleoni, Anand D. Sarwate, *Differentially private empirical risk minimization*, Journal of Machine Learning Research 12 (2011), Theorems 6 and 9 and Section 3 (privacy of output and objective perturbation). [https://www.jmlr.org/papers/v12/chaudhuri11a.html](https://www.jmlr.org/papers/v12/chaudhuri11a.html)
