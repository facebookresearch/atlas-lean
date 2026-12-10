# Basin of attraction of a fitness maximum

This page asks which starting phenotypes evolve to a given isolated local peak of log mean fitness. The mean phenotype follows the continuous-time multivariate breeder's (Lande) equation with a time-varying G-matrix, and the page uses the level sets of the fitness function to describe a region of such starting points.

The continuous-time multivariate breeder's (Lande) equation $\dot{\bar{\mathbf z}} = \mathbf{G}(t) \nabla \ln \bar W(\bar{\mathbf z})$ is a **modified-gradient system**

$$ \mathbf{x}' = P(t)\, \nabla f(x), \qquad \text{(E)} $$

with $P(t) = \mathbf{G}(t)$ the genetic variance-covariance matrix and $f = \ln \bar W$ the log mean fitness. Here $x = (x_1, \dots, x_n)$ is a point of $\mathbb{R}^n$, $\mathbf{x}$ is the corresponding $n \times 1$ column vector, $\mathbf{x}'$ is its derivative with respect to the time $t \ge 0$, and $\nabla f$ is the gradient of $f$. A critical point of $f$ is a point where $\nabla f = \mathbf{0}$.

**Hypotheses.** (H0) $D \subset \mathbb{R}^n$ is a domain, $f \in C^1(D)$ with $C^1$ gradient, and $P(t)$, $t \ge 0$, is an $n \times n$ matrix with $C^1$ entries that is positive semi-definite. (H1) $f$ has an isolated local maximum at $\bar x \in D$. (H2) $\bar x$ is an isolated critical point of $f$. (H3) the eigenvalue condition

$$ \int_0^\infty \lambda_1(P(t))\, dt = \infty $$

holds, where $\lambda_1(P(t))$ is the smallest eigenvalue of $P(t)$.

For a set $E$, $\partial E$ denotes its boundary and $\overline{E} = E \cup \partial E$ its closure. A solution of (E) *starting in* a set $E$ is a solution $x(t)$ with $x(t_0) \in E$ for some starting time $t_0 \ge 0$. It *converges to* $\bar x$ if it exists for all $t \ge t_0$ and $x(t) \to \bar x$ as $t \to \infty$.

**Theorem.** Assume (H0)-(H3), let $M = f(\bar x)$, $c < M$, and let $E_{c,\bar x}$ be the connected component containing $\bar x$ of the open set $\{\bar x\} \cup \{ x : c < f(x) < M \}$. If (H4) $E_{c,\bar x}$ is bounded with closure in $D$, (H5) $f = c$ on $\partial E_{c,\bar x}$, and (H6) $f$ has no critical point in $\overline{E_{c,\bar x}}$ other than $\bar x$, then every solution of (E) starting in $E_{c,\bar x}$ converges to $\bar x$.

## Depends on

- [Lande's gradient form of the response, genetic-covariance version](../../lande-s-selection-gradient/selected-shift-breeding-eq-gradient-gene.md)
- [Uniform asymptotic stability of fitness maxima](uniform-asymptotic-stability-of-fitness-maxima.md)

## Proof depends on

- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

The function $V(x) = f(\bar x) - f(x)$ is nonincreasing along solutions, since $V'(t) = -\nabla f^\top P(t) \nabla f \le 0$ by positive semi-definiteness, and $V' \le -\lambda_1(P(t)) |\nabla f(x(t))|^2$. For the basin, the sublevel structure of $f$ makes $E_{c,\bar x}$ positively invariant (solutions cannot cross the level set $f = c$ while $f$ is nondecreasing along them), and the same integral argument rules out accumulation away from $\bar x$ when no other critical points exist there.

## Sources

- Benjamin J. Ridenhour and Jerry R. Ridenhour, *Stability of equilibria in quantitative genetic models based on modified-gradient systems*, J. Biol. Dyn. 12(1) (2018), 39–50. <https://doi.org/10.1080/17513758.2017.1400598> Theorem 2 (Basin of Attraction), Section 3. Locators use the numbering of the preprint, titled *Stability of equilibria in modified-gradient systems*, arXiv:1608.04423.
