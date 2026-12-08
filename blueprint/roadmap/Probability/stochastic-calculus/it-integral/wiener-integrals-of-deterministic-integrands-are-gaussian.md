# Wiener integrals of deterministic integrands are Gaussian

Let $W$ be a real Brownian motion on $[0, T]$: $W(0) = 0$, its increments $W(t) - W(s)$ are centered Gaussian with variance $t - s$, and each increment is independent of $\{W(r) : r \le s\}$. For a deterministic $f \in L^2(0, T)$ let $\int_0^T f\, dW$ be its [Itô integral as an element of $L^2$](ito-integral-l2.md), the $L^2$ limit of the integrals $\sum_kc_k\big(W(t_k) - W(t_{k-1})\big)$ of step functions $\sum_kc_k\mathbf 1_{(t_{k-1}, t_k)}$ converging to $f$ in $L^2(0, T)$.

**Theorem.**

1. For deterministic $f_1, \dots, f_k \in L^2(0, T)$, the vector $\big(\int_0^T f_1\, dW, \dots, \int_0^T f_k\, dW\big)$ is centered Gaussian with covariance matrix $\big(\int_0^T f_if_j\, dt\big)_{i, j}$. In particular $\int_0^T f\, dW$ has law $\mathcal N\big(0, \int_0^T f^2\, dt\big)$.
2. Let $W^1, W^2, \dots$ be independent real Brownian motions on $[0, T]$. For deterministic $f_1, f_2, \dots \in L^2(0, T)$, the random variables $\int_0^T f_j\, dW^j$ are independent, with laws $\mathcal N\big(0, \int_0^T f_j^2\, dt\big)$. In particular, for a single deterministic $f \in L^2(0, T)$, the integrals $\int_0^T f\, dW^j$ are independent and identically distributed with law $\mathcal N\big(0, \int_0^T f^2\, dt\big)$.

For an integral over $[0, t]$ with $t \le T$, apply the theorem to $f\mathbf 1_{[0, t]}$.

**Proof.** *Step functions.* For step functions $g_i = \sum_kc_{ik}\mathbf 1_{(t_{k-1}, t_k)}$ on a common partition, each integral is a linear combination of the increments $W(t_k) - W(t_{k-1})$. These are independent centered Gaussians with variances $t_k - t_{k-1}$, so the vector of integrals is centered Gaussian, and its covariance is $\sum_kc_{ik}c_{jk}(t_k - t_{k-1}) = \int_0^T g_ig_j\, dt$.

*Part 1.* Choose step functions $g_i^{(n)} \to f_i$ in $L^2(0, T)$, on common partitions. Every linear combination $\sum_i\lambda_i\int g_i^{(n)}\, dW$ is centered Gaussian and converges in $L^2(\mathbb P)$ to $\sum_i\lambda_i\int f_i\, dW$ by the Itô isometry. By the [closure of Gaussian laws under $L^2$ limits](../../distributions/continuous/closure-of-gaussian-laws-under-l-limits/of-tendsto-e-lp-norm-real.md), the limit is Gaussian, centered as an $L^2$ limit of centered variables, and its variance is

$$
\lim_n\int\big(\sum_i\lambda_ig_i^{(n)}\big)^2 dt = \int\big(\sum_i\lambda_if_i\big)^2 dt.
$$

Since every linear combination is centered Gaussian with this variance, the vector is centered Gaussian with the stated covariance.

*Part 2.* For finitely many indices $j = 1, \dots, m$, the increments of $W^1, \dots, W^m$ over a common partition are independent centered Gaussians, so the step-function argument above, applied to all of them at once, shows that $\big(\int f_1\, dW^1, \dots, \int f_m\, dW^m\big)$ is centered Gaussian. Its off-diagonal covariances vanish, since they vanish for step functions, where increments of different Brownian motions are independent. A centered Gaussian vector with diagonal covariance has independent components, and independence of a sequence is the independence of all its finite subfamilies.

This is the Wiener integral in van Neerven's lecture notes, specialized to real-valued integrands and real or $\mathbb R^m$-valued Brownian motion: there a Brownian motion is an $L^2(0, T)$-isonormal process, whose finite families are jointly Gaussian with covariance given by the inner product, the integral of a step function is the isonormal process applied to it, and the integral and its isometry extend exactly to $L^2(0, T)$; independent Brownian motions $W^1, \dots, W^m$ together form an isonormal process on $L^2(0, T; \mathbb R^m)$.

## Expansion

Statement prerequisites:

- [Itô integral as an element of $L^2$](ito-integral-l2.md)

Proof prerequisites:

- [Closure of real Gaussian laws under $L^2$ limits](../../distributions/continuous/closure-of-gaussian-laws-under-l-limits/of-tendsto-e-lp-norm-real.md)

## Sources

- J. van Neerven, *Stochastic Evolution Equations*, lecture notes, TU Delft OpenCourseWare, Lecture 6, "Stochastic integration I: the Wiener integral" (PDF dated April 27, 2010), <https://ocw.tudelft.nl/wp-content/uploads/Lecture06.pdf>: Definition 6.2 and Propositions 6.3–6.4 (Brownian motion, centered Gaussian increments), p. 74; Definition 6.5 and the paragraph after it (isonormal processes are linear and jointly Gaussian), p. 75; Theorem 6.7, p. 75; Example 6.12 (independent Brownian motions as a cylindrical Brownian motion), p. 77; Theorem 6.14 (Gaussian step-function integrals and the Itô isometry), p. 78; Definition 6.15, its remarks and (6.2) (real-valued integrands are integrable exactly when square integrable, with the isometry), pp. 79–80.
