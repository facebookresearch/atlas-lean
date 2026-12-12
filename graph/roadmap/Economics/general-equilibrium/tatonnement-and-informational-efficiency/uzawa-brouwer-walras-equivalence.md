# Uzawa's Equivalence of Walras's Existence Theorem and Brouwer's Fixed Point Theorem

The existence of a competitive price for every continuous excess demand function obeying Walras's law is not merely a consequence of Brouwer's fixed point theorem: it is equivalent to it. So no proof of Walrasian existence in this generality can avoid fixed-point arguments.

## Statement

For $n \ge 1$ let $\Delta = \{p \in \mathbb{R}^n_+ : \sum_{i=1}^n p_i = 1\}$ be the price simplex, which is homeomorphic to a closed ball of dimension $n - 1$. Consider the two statements:

- $(\mathrm{W}_n)$ *Walras's existence theorem*: for every continuous map $Z \colon \Delta \to \mathbb{R}^n$ satisfying Walras's law $p \cdot Z(p) = 0$ for all $p \in \Delta$, there is $p^* \in \Delta$ with $Z(p^*) \le 0$ coordinatewise;
- $(\mathrm{B}_n)$ *Brouwer's fixed point theorem*: every continuous map $f \colon \Delta \to \Delta$ has a fixed point.

Then $(\mathrm{W}_n)$ and $(\mathrm{B}_n)$ are equivalent for every $n$. In $(\mathrm{W}_n)$, Walras's law further gives $Z_i(p^*) = 0$ whenever $p^*_i > 0$, so markets with a positive price clear exactly.

**Proof sketch.** *Brouwer implies Walras.* Given $Z$, put $m_i(p) = \max(Z_i(p), 0)$ and

$$
T(p) = \frac{p + m(p)}{1 + \sum_{j=1}^n m_j(p)},
$$

a continuous self-map of $\Delta$. At a fixed point $p^*$, $p^* \sum_j m_j(p^*) = m(p^*)$. Taking the inner product with $Z(p^*)$ and using $p^* \cdot Z(p^*) = 0$ gives $\sum_i Z_i(p^*)\, m_i(p^*) = \sum_i m_i(p^*)^2 = 0$, so $m(p^*) = 0$, that is $Z(p^*) \le 0$.

*Walras implies Brouwer.* Given $f$, put

$$
\mu(p) = \frac{p \cdot f(p)}{p \cdot p}, \qquad Z(p) = f(p) - \mu(p)\, p ,
$$

which is continuous on $\Delta$ and satisfies $p \cdot Z(p) = 0$. Let $p^*$ satisfy $Z(p^*) \le 0$, that is $f(p^*) \le \mu(p^*)\, p^*$. Then $\sum_i p^*_i \bigl(\mu(p^*)\, p^*_i - f_i(p^*)\bigr) = 0$ is a sum of nonnegative terms, so $f_i(p^*) = \mu(p^*)\, p^*_i$ whenever $p^*_i > 0$, while $0 \le f_i(p^*) \le 0$ whenever $p^*_i = 0$. Hence $f(p^*) = \mu(p^*)\, p^*$, and summing coordinates gives $\mu(p^*) = 1$, so $f(p^*) = p^*$.

## Depends on

- [Walras's Law for Excess Demand](../dot-product-excess-demand-eq-zero.md)
- [Existence of Zero Excess Demand via Brouwer](../existence-of-competitive-equilibrium/exists-excess-demand-eq-zero-of-brouwer.md)

## Proof depends on

- [Existence of Zero Excess Demand via Brouwer](../existence-of-competitive-equilibrium/exists-excess-demand-eq-zero-of-brouwer.md)
- [Walras's Law for Excess Demand](../dot-product-excess-demand-eq-zero.md)

## Sources

- Hirofumi Uzawa, "Walras's Existence Theorem and Brouwer's Fixed-Point Theorem", *The Economic Studies Quarterly* 13(1):59–62, 1962; reprinted in *Preference, Production, and Capital*, Cambridge University Press, 1989, pp. 175–178, [doi:10.1017/cbo9780511664496.013](https://doi.org/10.1017/cbo9780511664496.013).
