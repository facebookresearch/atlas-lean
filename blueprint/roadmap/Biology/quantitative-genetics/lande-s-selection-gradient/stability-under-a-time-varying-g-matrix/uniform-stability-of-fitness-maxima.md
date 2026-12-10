# Uniform stability of fitness maxima

This page asks whether the mean phenotype stays near an isolated local peak of log mean fitness once it starts close to it. The mean phenotype follows the continuous-time multivariate breeder's (Lande) equation, and its G-matrix may change over time or be singular at times.

The continuous-time multivariate breeder's (Lande) equation $\dot{\bar{\mathbf z}} = \mathbf{G}(t) \nabla \ln \bar W(\bar{\mathbf z})$, where $\bar{\mathbf z}$ is the vector of mean phenotypes, $\mathbf{G}(t)$ the genetic variance-covariance matrix at time $t$ and $\bar W$ the mean fitness, is a **modified-gradient system**

$$ \mathbf{x}' = P(t)\, \nabla f(x), \qquad \text{(E)} $$

with $P(t) = \mathbf{G}(t)$ the genetic variance-covariance matrix and $f = \ln \bar W$ the log mean fitness. Here $x = (x_1, \dots, x_n)$ is a point of $\mathbb{R}^n$, $\mathbf{x} = [x_1 \ \cdots \ x_n]^T$ is the corresponding $n \times 1$ column vector, $\mathbf{x}'$ is its derivative with respect to the time $t \ge 0$, and $\nabla f$ is the gradient of $f$. A function is $C^1$ when it is continuous with continuous partial derivatives. A domain is an open connected set. A symmetric matrix $P$ is positive semi-definite when $\mathbf{v}^T P \mathbf{v} \ge 0$ for every vector $\mathbf{v}$.

**Hypotheses.** (H0) $D \subset \mathbb{R}^n$ is a domain, $f \in C^1(D)$ is real-valued with $C^1$ gradient, and $P(t)$, $t \ge 0$, is an $n \times n$ matrix with $C^1$ entries that is positive semi-definite. (H1) $f$ has an isolated local maximum at $\bar x \in D$, that is, $f(x) < f(\bar x)$ for all $x \ne \bar x$ in some ball around $\bar x$.

Under (H1), $\nabla f(\bar x) = \mathbf{0}$, so the constant function $x(t) = \bar x$ is an equilibrium (constant in time) solution of (E). Distances use the Euclidean norm $|\cdot|$. An equilibrium $\bar x$ of (E) is *uniformly stable* if for every $\varepsilon > 0$ there is a $\delta > 0$ such that every solution $x(t)$ of (E) with $|x(t_0) - \bar x| < \delta$ at some starting time $t_0 \ge 0$ satisfies $|x(t) - \bar x| < \varepsilon$ for all $t \ge t_0$. The number $\delta$ does not depend on $t_0$.

**Theorem.** Under (H0) and (H1), $\bar x$ is a uniformly stable equilibrium of (E).

## Depends on

- [Lande's gradient form of the response, genetic-covariance version](../../lande-s-selection-gradient/selected-shift-breeding-eq-gradient-gene.md)

## Proof depends on

- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

The function $V(x) = f(\bar x) - f(x)$ is positive near $\bar x$ (by H1) and nonincreasing along solutions, since $V'(t) = -\nabla f^\top P(t) \nabla f \le 0$ by positive semi-definiteness; this gives uniform stability.

## Sources

- Benjamin J. Ridenhour and Jerry R. Ridenhour, *Stability of equilibria in quantitative genetic models based on modified-gradient systems*, J. Biol. Dyn. 12(1) (2018), 39–50. <https://doi.org/10.1080/17513758.2017.1400598> Theorem 1(i), Section 2. Locators use the numbering of the preprint, titled *Stability of equilibria in modified-gradient systems*, arXiv:1608.04423.
