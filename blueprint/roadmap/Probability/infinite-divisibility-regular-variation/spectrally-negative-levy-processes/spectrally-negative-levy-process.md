# Spectrally negative Lévy process and its Laplace exponent

Let $X$ be a [Lévy process](levy-process.md). The law of $X_1$ is infinitely divisible, since for every $n \ge 1$ it is the law of the sum of the $n$ independent, identically distributed increments $X_{k/n} - X_{(k-1)/n}$; let $(\gamma, \sigma, \nu)$ be its triple in the [Lévy–Khintchin representation](../levy-khintchin.md), so that $\nu$, the Lévy measure of $X$, is a measure on $\mathbb R$ with $\nu(\{0\}) = 0$ and $\int \min(1, x^2)\, d\nu(x) < \infty$. The process $X$ is spectrally negative if $\nu((0, \infty)) = 0$ and its paths are not monotone; this excludes a decreasing subordinator and a pure increasing linear drift. Its Laplace exponent is

$$\psi(\lambda) = \gamma\lambda + \frac{\sigma^2}{2}\lambda^2 + \int_{(-\infty, 0)} \bigl(e^{\lambda x} - 1 - \lambda x \mathbf 1_{\{|x| \le 1\}}\bigr)\, \nu(dx), \qquad \lambda \ge 0,$$

the characteristic exponent of the representation evaluated at $t = -i\lambda$; the integral converges because the integrand is $O(x^2)$ for $|x| \le 1$ and bounded by $1$ for $x < -1$. For $q \ge 0$ the right inverse of $\psi$ is $\Phi(q) = \sup\{\lambda \ge 0 : \psi(\lambda) = q\}$, which is the largest root of $\psi(\lambda) = q$ by the [strict convexity and growth of the Laplace exponent](laplace-exponent-is-strictly-convex-and-unbounded.md).

## Depends on

- [Lévy process](levy-process.md): the process.
- [Lévy–Khintchin representation on the real line](../levy-khintchin.md): the triple $(\gamma, \sigma, \nu)$ of the infinitely divisible law of $X_1$.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 1.1, equations (1.1)–(1.3), written here with the truncation $\mathbf 1_{\{|x| \le 1\}}$ of the Lévy–Khintchin page.
