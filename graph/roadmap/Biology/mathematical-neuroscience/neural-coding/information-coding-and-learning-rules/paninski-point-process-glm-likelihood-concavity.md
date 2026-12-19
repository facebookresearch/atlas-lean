# Paninski concavity of the point-process GLM log-likelihood

For point-process encoding models with stimulus filters and spike-history terms, the log-likelihood is concave in all parameters whenever the nonlinearity is convex and log-concave, so maximum-likelihood fitting has no non-global local maxima.

Let spikes $t_1 < \dots < t_n$ in $[0, T]$ be observed with conditional intensity $\lambda(t) = f\big(k \cdot x(t) + h \cdot y(t) + b\big)$, where $x(t)$ is the stimulus history, $y(t)$ the spike-history vector, $\theta = (k, h, b)$ the parameters, and $f : \mathbb{R} \to (0, \infty)$ is convex and $\log f$ is concave.

**Theorem (Paninski, 2004).** Under the hypotheses above, the point-process log-likelihood

$$
\ell(\theta) = \sum_{i=1}^{n} \log f\big(k \cdot x(t_i) + h \cdot y(t_i) + b\big) - \int_0^T f\big(k \cdot x(t) + h \cdot y(t) + b\big)\, dt
$$

is concave in $\theta$. Hence every local maximum is global and the set of maximizers is convex; a maximizer exists whenever $\ell$ is coercive ($\ell(\theta) \to -\infty$ as $|\theta| \to \infty$), and it is unique whenever $\ell$ is strictly concave. Neither holds automatically: an intercept-only exponential model observed in a window with no spikes has $\ell(b) = -T e^b$, whose supremum is not attained. Examples of admissible nonlinearities are $f = \exp$ and $f(u) = \log(1 + e^u)$.

## Depends on

None.

## Proof depends on

- [Conditional intensity function and spike-train point-process log-likelihood](../spike-train-point-processes/conditional-intensity-and-spike-train-likelihood.md)
- [Prékopa–Leindler inequality](../../../../Geometry/convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/prekopa-leindler.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Point-process likelihood of a cascade GLM with spike-history terms.
2. Concavity from convexity of f (integral term) and log-concavity of f (sum term).
3. Existence under coercivity and uniqueness under strict concavity, with the no-spike counterexample.

## Sources

- [L. Paninski, *Maximum likelihood estimation of cascade point-process neural encoding models*, Network: Comput. Neural Syst. 15 (2004), 243-262](https://doi.org/10.1088/0954-898X_15_4_002)
