# Uniform asymptotic stability of fitness maxima

This page asks when a mean phenotype that starts near an isolated local peak of log mean fitness converges to that peak. The mean phenotype follows the continuous-time multivariate breeder's (Lande) equation, and its G-matrix may change over time or be singular at times.

The continuous-time multivariate breeder's (Lande) equation $\dot{\bar{\mathbf z}} = \mathbf{G}(t) \nabla \ln \bar W(\bar{\mathbf z})$, where $\bar{\mathbf z}$ is the vector of mean phenotypes, $\mathbf{G}(t)$ the genetic variance-covariance matrix at time $t$ and $\bar W$ the mean fitness, is a **modified-gradient system**

$$ \mathbf{x}' = P(t)\, \nabla f(x), \qquad \text{(E)} $$

with $P(t) = \mathbf{G}(t)$ the genetic variance-covariance matrix and $f = \ln \bar W$ the log mean fitness. Here $x = (x_1, \dots, x_n)$ is a point of $\mathbb{R}^n$, $\mathbf{x} = [x_1 \ \cdots \ x_n]^T$ is the corresponding $n \times 1$ column vector, $\mathbf{x}'$ is its derivative with respect to the time $t \ge 0$, and $\nabla f$ is the gradient of $f$. A function is $C^1$ when it is continuous with continuous partial derivatives. A domain is an open connected set. A symmetric matrix $P$ is positive semi-definite when $\mathbf{v}^T P \mathbf{v} \ge 0$ for every vector $\mathbf{v}$. A critical point of $f$ is a point where $\nabla f = \mathbf{0}$.

**Hypotheses.** (H0) $D \subset \mathbb{R}^n$ is a domain, $f \in C^1(D)$ is real-valued with $C^1$ gradient, and $P(t)$, $t \ge 0$, is an $n \times n$ matrix with $C^1$ entries that is positive semi-definite. (H1) $f$ has an isolated local maximum at $\bar x \in D$, that is, $f(x) < f(\bar x)$ for all $x \ne \bar x$ in some ball around $\bar x$. (H2) $\bar x$ is an isolated critical point of $f$, that is, some ball around $\bar x$ contains no other critical point of $f$. (H3) the eigenvalue condition

$$ \int_0^\infty \lambda_1(P(t))\, dt = \infty $$

holds, where $\lambda_1(P(t))$ is the smallest eigenvalue of $P(t)$.

Under (H1), $\nabla f(\bar x) = \mathbf{0}$, so the constant function $x(t) = \bar x$ is an equilibrium (constant in time) solution of (E). Distances use the Euclidean norm $|\cdot|$. The equilibrium $\bar x$ is *uniformly stable* if for every $\varepsilon > 0$ there is a $\delta > 0$ such that every solution $x(t)$ of (E) with $|x(t_0) - \bar x| < \delta$ at some starting time $t_0 \ge 0$ satisfies $|x(t) - \bar x| < \varepsilon$ for all $t \ge t_0$. It is *uniformly asymptotically stable* if it is uniformly stable and there is a $\delta_0 > 0$, the same for every starting time $t_0 \ge 0$, such that every solution with $|x(t_0) - \bar x| < \delta_0$ satisfies $x(t) \to \bar x$ as $t \to \infty$. This definition says nothing about the rate of convergence.

**Theorem.** Under (H0)-(H3), $\bar x$ is uniformly asymptotically stable as an equilibrium of (E).

## Depends on

- [Lande's gradient form of the response, genetic-covariance version](../../lande-s-selection-gradient/selected-shift-breeding-eq-gradient-gene.md)

## Proof depends on

- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)
- [Uniform stability of fitness maxima](uniform-stability-of-fitness-maxima.md)

## Expansion

The function $V(x) = f(\bar x) - f(x)$ is positive near $\bar x$ (by H1) and nonincreasing along solutions, since $V'(t) = -\nabla f^\top P(t) \nabla f \le 0$ by positive semi-definiteness. Moreover $V' \le -\lambda_1(P(t)) |\nabla f(x(t))|^2$. If a solution stayed in an annulus around $\bar x$, where $|\nabla f|$ is bounded below by (H2), integrating and using (H3) would force $V \to -\infty$, a contradiction; uniformity in the starting time follows because the estimate depends only on the integral of $\lambda_1$. So a fitness peak is reached even when the G-matrix changes over time or is singular at times (genetic constraints in some directions), provided the smallest genetic variance is not integrable: the population cannot be permanently starved of variation in any direction.

## Sources

- Benjamin J. Ridenhour and Jerry R. Ridenhour, *Stability of equilibria in quantitative genetic models based on modified-gradient systems*, J. Biol. Dyn. 12(1) (2018), 39–50. <https://doi.org/10.1080/17513758.2017.1400598> Theorem 1(ii), Section 2. Locators use the numbering of the preprint, titled *Stability of equilibria in modified-gradient systems*, arXiv:1608.04423.
