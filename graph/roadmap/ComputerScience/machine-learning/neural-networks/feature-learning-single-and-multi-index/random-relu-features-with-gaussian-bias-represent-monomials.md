# Random ReLU features with Gaussian bias represent monomials on |x| ≤ 1

Averaging a bounded weight against the random ReLU feature $\sigma(a x + b)$, with a random sign $a$ and a standard Gaussian bias $b$, reproduces every monomial $x^k$ exactly on $[-1, 1]$.

Let $\sigma(t) = \max(0, t)$ and let $k \ge 0$ be an integer.

1. **Uniform bias (Lemma 17).** Let $a \sim \mathrm{Unif}\{-1, 1\}$ and $b \sim \mathrm{Unif}([-1, 1])$ be independent. Define $\bar v_0(a, b) = 6b$, $\bar v_1(a, b) = 2a$ and, for $k \ge 2$,

    $$
    \bar v_k(a, b) = 2(1 - a) \, k (k - 1) \, b^{k-2} - 6 (k - 1) \, b + 2 k a ,
    $$

    which is $2(1 - a) f''(b) - [f'(1) - f(1)] \, \bar v_0(a, b) + f'(1) \, \bar v_1(a, b)$ for $f(t) = t^k$. Then for every $x \in [-1, 1]$,

    $$
    \mathbb{E}\bigl[\bar v_k(a, b) \, \sigma(a x + b)\bigr] = x^k ,
    $$

    and $\sup_{a, b} |\bar v_k(a, b)|$ is bounded by a constant depending only on $k$.
2. **Gaussian bias (Corollary 18).** Let $a \sim \mathrm{Unif}\{-1, 1\}$ and $b \sim \mathcal{N}(0, 1)$ be independent, let $\mu(b) = e^{-b^2/2} / \sqrt{2\pi}$ be the density of $b$, and define

    $$
    v_k(a, b) = \mathbf{1}[|b| \le 1] \, \frac{\bar v_k(a, b)}{2 \mu(b)} .
    $$

    Then $\mathbb{E}[v_k(a, b) \, \sigma(a x + b)] = x^k$ for every $x \in [-1, 1]$, and $\sup_{a, b} |v_k(a, b)|$ is bounded by a constant depending only on $k$.

## Depends on

None.

## Proof depends on

None.

## Proof outline

For $|x| \le 1$, direct integration gives $\mathbb{E}[6b \, \sigma(ax + b)] = \frac{3}{2} \bigl[\int_{-x}^1 b (x + b) \, db + \int_x^1 b (b - x) \, db\bigr] = 1$ and $\mathbb{E}[2a \, \sigma(ax + b)] = x$. For $f$ of class $C^2$ on $[-1, 1]$, integration by parts gives $\mathbb{E}[2(1 - a) f''(b) \sigma(ax + b)] = \int_x^1 f''(b)(b - x) \, db = f(x) + [f'(1) - f(1)] - f'(1) x$, and the two correction terms cancel the constant and linear parts. Item 2 follows from item 1 by the change of measure from $\mathcal{N}(0, 1)$, restricted to $[-1, 1]$, to $\mathrm{Unif}([-1, 1])$, whose density there is $\frac{1}{2}$; $\mu$ is bounded below on $[-1, 1]$.

## Sources

- A. Damian, J. D. Lee, and M. Soltanolkotabi, *Neural networks can learn representations with gradient descent*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 5413–5452, Appendix A.2.1, Lemma 17 and Corollary 18. <https://proceedings.mlr.press/v178/damian22a.html>
