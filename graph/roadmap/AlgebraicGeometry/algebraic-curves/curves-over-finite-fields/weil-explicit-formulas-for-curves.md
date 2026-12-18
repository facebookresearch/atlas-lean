# Weil explicit-formula upper bound for rational points on curves

For any curve $C$ of genus $g \ge 1$ over $\mathbb{F}_q$ and nonnegative trigonometric polynomial $\psi(\theta) = 1 + 2\sum_{m=1}^d c_m \cos(m\theta) \ge 0$ with $c_m \ge 0$, the point count obeys Serre's explicit-formula inequality.

Let $C$ be a smooth, projective, geometrically irreducible curve of genus $g \ge 1$ over $\mathbb{F}_q$, and let $c_1, \dots, c_d \ge 0$ be real numbers (not all zero) such that the cosine polynomial

$$
\psi(\theta) = 1 + 2\sum_{m=1}^{d} c_m \cos(m\theta) \ge 0 \qquad \text{for all } \theta \in \mathbb{R}.
$$

Set $\Psi_d(t) = \sum_{m=1}^{d} c_m t^m$. Then the number of $\mathbb{F}_q$-rational points of $C$ satisfies **Serre's explicit-formula bound**:

$$
\#C(\mathbb{F}_q) \le \frac{g}{\Psi_d(q^{-1/2})} + 1 + \frac{\Psi_d(q^{1/2})}{\Psi_d(q^{-1/2})}.
$$

More generally, letting $a_n$ denote the number of closed points of $C$ of degree $n$, the full explicit formula gives

$$
\sum_{n=1}^{d} n\, a_n \sum_{r \ge 1,\, nr \le d} c_{nr}\, q^{-nr/2} \le g + \Psi_d(q^{-1/2}) + \Psi_d(q^{1/2}),
$$

from which the Oesterlé bound is obtained by optimizing $c_1, \dots, c_d \ge 0$ via linear programming.

## Depends on

- [Hasse–Weil bound for curves over finite fields](hasse-weil-bound-for-curves.md)

## Proof depends on

- [Hasse–Weil bound for curves over finite fields](hasse-weil-bound-for-curves.md)

## Expansion

Write the reciprocal roots of $L(C/\mathbb{F}_q, T)$ as $\alpha_j = \sqrt{q}\, e^{i\theta_j}$, sum $0 \le \sum_{j=1}^{2g} \psi(\theta_j) = 2g + 2\sum_{m=1}^d c_m q^{-m/2}(q^m + 1 - N_m)$, and use $N_m \ge N_1$ (or $N_m = \sum_{n \mid m} n a_n$) with $c_m \ge 0$.

## Sources

- J.-P. Serre, *Rational Points on Curves over Finite Fields*, Documents Mathématiques 18, Société Mathématique de France, 2020 (lectures at Harvard University, 1985), Chapter 2, Theorem 2.3.1.
- R. Schoof, "Algebraic curves over $\mathbb{F}_2$ with many rational points", *Journal of Number Theory* **41** (1992), 6–14, [doi:10.1016/0022-314X(92)90079-5](https://doi.org/10.1016/0022-314X(92)90079-5).
