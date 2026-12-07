# Boué–Dupuis variational representation for Brownian functionals

The Boué–Dupuis formula expresses the negative log-exponential moment of any bounded measurable Brownian functional as the infimal sum of the shifted functional expectation and a quadratic control energy.

Let $T > 0$, let $m \ge 1$, and let $(W_t)_{t \in [0, T]}$ be a standard $m$-dimensional Brownian motion on a filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \in [0, T]}, \mathbb{P})$ satisfying the usual conditions. Let $\mathcal{A}$ be the class of $(\mathcal{F}_t)$-progressively measurable $\mathbb{R}^m$-valued processes $u = (u_t)_{t \in [0, T]}$ such that $\mathbb{E}\bigl[\int_0^T |u_t|^2\,dt\bigr] < \infty$.

**Theorem (Boué–Dupuis variational formula).** For every bounded Borel measurable functional $F : C_0([0, T], \mathbb{R}^m) \to \mathbb{R}$,

$$
-\log \mathbb{E}\!\left[\exp\bigl(-F(W)\bigr)\right] = \inf_{u \in \mathcal{A}} \mathbb{E}\!\left[F\!\left(W + \int_0^\cdot u_s\, ds\right) + \frac{1}{2} \int_0^T |u_s|^2\, ds\right].
$$

Rescaling by $\varepsilon > 0$ ($W \mapsto \sqrt{\varepsilon} W$, $F \mapsto F/\varepsilon$) yields the small-noise Laplace principle representation

$$
-\varepsilon \log \mathbb{E}\!\left[\exp\!\left(-\frac{F(\sqrt{\varepsilon} W)}{\varepsilon}\right)\right] = \inf_{u \in \mathcal{A}} \mathbb{E}\!\left[F\!\left(\sqrt{\varepsilon} W + \int_0^\cdot u_s\, ds\right) + \frac{1}{2} \int_0^T |u_s|^2\, ds\right],
$$

which reduces large deviation principles for multiscale diffusions and SPDEs to tightness and weak-convergence identification of controlled stochastic equations.

## Depends on

- [Girsanov's theorem for bounded progressive drift](../../../stochastic-calculus/it-s-formula/girsanov-change-of-measure-for-bounded-drift.md)
- [Varadhan's integral lemma](../../varadhan-s-integral-lemma/tendsto-log-lintegral-exp.md)
- [Multidimensional Brownian motion](../../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Girsanov's theorem for bounded progressive drift](../../../stochastic-calculus/it-s-formula/girsanov-change-of-measure-for-bounded-drift.md)
- [Multidimensional Brownian motion](../../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Sources

- M. Boué and P. Dupuis, *A variational representation for certain functionals of Brownian motion*, Ann. Probab. 26 (1998), 1641–1659, Theorem 3.1, [Project Euclid](https://doi.org/10.1214/aop/1022855876).
- A. Budhiraja and P. Dupuis, *Analysis and Approximation of Rare Events: Representations and Weak Convergence Methods*, Probability Theory and Stochastic Modelling 94, Springer (2019), Chapter 3, Theorem 3.17, [Springer](https://doi.org/10.1007/978-1-4939-9579-0).
