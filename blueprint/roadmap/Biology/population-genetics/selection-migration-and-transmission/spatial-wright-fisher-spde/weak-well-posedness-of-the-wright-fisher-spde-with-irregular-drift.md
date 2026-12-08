# Weak well-posedness of the Wright–Fisher SPDE with irregular drift

**Equation.** For an allele frequency field $u_t(x) \in [0, 1]$, $t \ge 0$, $x \in \mathbb{R}$, consider the one-dimensional Wright–Fisher stochastic heat equation

$$\partial_t u_t = \tfrac12 \Delta u_t + b(u_t) + \sqrt{u_t(1 - u_t)}\, \dot W, \qquad u_0 = f,$$

where $\dot W$ is space-time white noise and $f \in \mathcal C(\mathbb{R}, [0, 1])$. The drift is a power series with a possible jump at $1$,

$$b(z) = \sum_{k=0}^\infty b_k z^k + b_\infty \mathbf 1_{\{1\}}(z), \qquad z \in [0, 1],$$

with real coefficients $(b_k)_{k \in \mathbb{N} \cup \{\infty\}}$ satisfying $b(0) \ge 0 \ge b(1) > -\infty$.

**Theorem.** If there is $R \ge 1$ such that

$$b_1 \le -\sum_{k \in \bar{\mathbb N} \setminus \{1\}} |b_k|\, R^{k-1},$$

then the equation is weakly well posed: a $[0, 1]$-valued continuous weak solution exists and its law is unique.

## Remarks

The class contains drifts that are irregular where the noise coefficient is non-Lipschitz and degenerate. For $q \in (0, 1)$, setting $b_0 = 0$, $b_k = (-1)^k\binom{q}{k-1}$ for $k \in \mathbb{N}$ and $b_\infty = 0$ gives $b(z) = -(1-z)^q z$ for $z \in [0, 1]$, and the condition holds with $R = 1$; setting $b_k = 0$ for every finite $k \ne 1$, $b_1 = -1$ and $b_\infty \in [-1, 1]$ gives $b(z) = -z + b_\infty \mathbf 1_{\{1\}}(z)$. Since $w = 1 - u$ is then the unique in law solution of the equation with drift $-b(1 - w)$ and initial value $1 - f$, this gives weak well-posedness of

$$\partial_t w_t = \tfrac12 \Delta w_t + w_t^q (1 - w_t) + \sqrt{w_t(1 - w_t)}\, \dot W \qquad\text{and}\qquad \partial_t w_t = \tfrac12 \Delta w_t + 1 - w_t - b_\infty \mathbf 1_{\{0\}}(w_t) + \sqrt{w_t(1 - w_t)}\, \dot W,$$

with a Hölder drift near $0$ in the first and, for $b_\infty = 1$, the drift $\mathbf 1_{(0,1]}(w) - w$, discontinuous at $w = 0$, in the second. Pathwise uniqueness for these equations is open, even for zero drift.

**The source's version.** The source's abstract says: "This class of drifts includes non-Lipschitz drifts like $b(u) = u^q(1-u)$ for every $q \in (0, 1)$, and some discontinuous drifts like $b(u) = \mathbf 1_{(0,1]}(u) - u$" (Abstract). Its Section 1.3 obtains both equations through $w = 1 - u$: "Now $w = 1 - u$ will be the unique in law solution to the SPDE" (1.7) (Section 1.3.1), and "By defining $w_t = 1 - u_t$, we obtain a unique in law solution $(w_t(x))_{t \ge 0, x \in \mathbb{R}}$ to the SPDE" (1.8) (Section 1.3.2).

## Expansion

Uniqueness in law comes from a moment duality. For products $\prod_i u_t(x_i)$ the dual is a branching–coalescing Brownian particle system: particles move as Brownian motions, pairs coalesce at rate given by their intersection local time (the dual of the Wright–Fisher noise), and each particle branches at rate $\mu$ into a random number of offspring in $\bar{\mathbb N} = \mathbb N \cup \{\infty\}$ with an offspring law built from the coefficients $b_k$, and the remaining drift contributes an exponential weight to the duality formula. The coefficient condition with radius $R$ makes the exponential weight in the duality formula integrable, using that coalescence keeps the expected number of particles bounded on finite time intervals (a $C N_0/\sqrt{s}$ bound). Existence follows by approximation with smooth drifts and tightness.

Derived here, not stated in the source: neither $u^q(1-u)$ nor $\mathbf 1_{(0,1]}(u) - u$ is of the form $\sum_k b_k z^k + b_\infty \mathbf 1_{\{1\}}(z)$ of the theorem: a power series that converges on $[0,1]$ is real-analytic on $[0,1)$, while $u^q$ is not differentiable at $0$; and that form can be discontinuous only at $1$, while $\mathbf 1_{(0,1]}(u) - u$ jumps at $0$.

## Sources

- Clayton Barnes, Leonid Mytnik and Zhenyao Sun, "Wright–Fisher stochastic heat equations with irregular drifts", Probab. Theory Related Fields 194 (2026), 1711–1786, <https://doi.org/10.1007/s00440-025-01398-1>. Numbering follows the arXiv version, arXiv:2402.11160v2 (2024): the abstract, Theorem 1.1, the examples of Sections 1.3.1–1.3.2, Theorem 1.4 and Proposition 2.2, <https://doi.org/10.48550/arXiv.2402.11160>.
