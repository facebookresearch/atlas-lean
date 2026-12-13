# Uzawa's equivalence of Walras's existence theorem and Brouwer's fixed-point theorem

For $n \ge 1$ let $\Delta = \{p \in \mathbb{R}^n_+ : \sum_{i=1}^n p_i = 1\}$ be the [price simplex of normalized prices](../price-simplex.md).

1. *Walras-to-Brouwer reduction.* For every continuous excess-demand map $Z \colon \Delta \to \mathbb{R}^n$ satisfying Walras's law $p \cdot Z(p) = 0$ for all $p \in \Delta$, define $m_i(p) = \max(Z_i(p), 0)$ and

    $$
    T(p) = \frac{p + m(p)}{1 + \sum_{j=1}^n m_j(p)} .
    $$

    Then $T$ is a continuous self-map of $\Delta$, and a point $p^* \in \Delta$ satisfies $T(p^*) = p^*$ if and only if $Z(p^*) \le 0$ coordinatewise.
2. *Brouwer-to-Walras reduction.* For every continuous self-map $f \colon \Delta \to \Delta$, define

    $$
    \mu(p) = \frac{p \cdot f(p)}{p \cdot p}, \qquad Z(p) = f(p) - \mu(p)\, p .
    $$

    Then $Z \colon \Delta \to \mathbb{R}^n$ is continuous and satisfies Walras's law $p \cdot Z(p) = 0$ for all $p \in \Delta$, and a point $p^* \in \Delta$ satisfies $Z(p^*) \le 0$ coordinatewise if and only if $f(p^*) = p^*$.

## Remarks

The two constructive reductions establish the equivalence of Walras's existence theorem $(\mathrm{W}_n)$ (every continuous $Z \colon \Delta \to \mathbb{R}^n$ with $p \cdot Z(p) = 0$ admits $p^* \in \Delta$ with $Z(p^*) \le 0$) and Brouwer's fixed-point theorem $(\mathrm{B}_n)$ (every continuous $f \colon \Delta \to \Delta$ has a fixed point) for every $n \ge 1$, preserving the constructive content of Uzawa's theorem even when $(\mathrm{B}_n)$ is already known. At any $p^*$ with $Z(p^*) \le 0$, Walras's law further implies $Z_i(p^*) = 0$ whenever $p^*_i > 0$.

## Proof sketch

1. *Part 1.* Since $m_i(p) \ge 0$ and $\sum_i p_i = 1$, $T$ is continuous and maps $\Delta$ into $\Delta$. If $Z(p^*) \le 0$, then $m(p^*) = 0$ and $T(p^*) = p^*$. Conversely, if $T(p^*) = p^*$, then $p^* \sum_j m_j(p^*) = m(p^*)$; taking the inner product with $Z(p^*)$ and using $p^* \cdot Z(p^*) = 0$ gives $\sum_i Z_i(p^*)\, m_i(p^*) = \sum_i m_i(p^*)^2 = 0$, so $m(p^*) = 0$, i.e., $Z(p^*) \le 0$.
2. *Part 2.* On $\Delta$, $p \cdot p \ge 1/n > 0$, so $\mu$ and $Z$ are continuous, and $p \cdot Z(p) = p \cdot f(p) - \mu(p)(p \cdot p) = 0$. If $f(p^*) = p^*$, then $\mu(p^*) = 1$ and $Z(p^*) = 0 \le 0$. Conversely, if $Z(p^*) \le 0$, then $f(p^*) \le \mu(p^*)\, p^*$ and $\sum_i p^*_i \bigl(\mu(p^*)\, p^*_i - f_i(p^*)\bigr) = 0$ is a sum of nonnegative terms, so $f_i(p^*) = \mu(p^*)\, p^*_i$ whenever $p^*_i > 0$, while $0 \le f_i(p^*) \le 0$ whenever $p^*_i = 0$. Thus $f(p^*) = \mu(p^*)\, p^*$, and summing coordinates yields $\mu(p^*) = 1$, hence $f(p^*) = p^*$.

## Depends on

- [Price simplex of normalized prices](../price-simplex.md)

## Sources

- Hirofumi Uzawa, "Walras's Existence Theorem and Brouwer's Fixed-Point Theorem", *The Economic Studies Quarterly* 13(1):59–62, 1962; reprinted in *Preference, Production, and Capital*, Cambridge University Press, 1989, pp. 175–178, [doi:10.1017/cbo9780511664496.013](https://doi.org/10.1017/cbo9780511664496.013).
