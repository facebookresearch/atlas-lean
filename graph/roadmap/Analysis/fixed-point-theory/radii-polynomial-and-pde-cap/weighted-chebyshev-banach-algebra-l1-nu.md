# Weighted Chebyshev Banach algebra l^1_nu

The space $\ell^1_\nu$ of geometrically decaying Chebyshev series coefficients with weight $\nu > 1$ equipped with discrete Chebyshev convolution forms the Banach-algebra sequence space for validated analytic Chebyshev numerics.

Let $\nu > 1$ be a real geometric decay weight and $n \ge 1$ an integer dimension (van den Berg and Sheombarsing 2021, Section 2.2).

1. **Weighted Chebyshev sequence space:** The **weighted Chebyshev space** $\ell^1_{(\nu, n)}$ consists of all sequences $a = (a_k)_{k \in \mathbb{N}_0}$ with $a_k \in \mathbb{R}^n$ satisfying

$$
\|a\|_{(\nu, n)} := \max_{1 \le j \le n} \left( |[a_0]_j| + 2 \sum_{k=1}^\infty |[a_k]_j| \, \nu^k \right) < \infty,
$$

identifying scalar sequences ($n = 1$, denoted $\ell^1_\nu := \ell^1_{(\nu, 1)}$ with norm $\|\cdot\|_\nu$) with the Chebyshev series $u(x) = a_0 + 2 \sum_{k=1}^\infty a_k T_k(x)$ on $x \in [-1, 1]$ (where $T_k(\cos\theta) = \cos(k\theta)$).

2. **Discrete Chebyshev convolution:** Given $a, b \in \ell^1_\nu$, their **Chebyshev convolution product** $a * b$ is defined by

$$
(a * b)_k := \sum_{\substack{k_1 + k_2 = k \\ k_1, k_2 \in \mathbb{Z}}} a_{|k_1|} b_{|k_2|} \qquad (k \in \mathbb{N}_0),
$$

extended componentwise to $\ell^1_{(\nu, n)}$. By Proposition 3 of van den Berg and Sheombarsing (2021), $(\ell^1_{(\nu, n)}, *)$ is a Banach algebra satisfying $\|a * b\|_{(\nu, n)} \le \|a\|_{(\nu, n)} \|b\|_{(\nu, n)}$.

## Depends on

- [Chebyshev coefficients of analytic functions](../../approximation-theory/chebyshev-series-and-interpolation/norm-cheb-coeff-le-of-analytic.md)
- [Bernstein ellipse](../../approximation-theory/chebyshev-series-and-interpolation/bernstein-ellipse.md)

## Proof depends on

None.

## Sources

- J. B. van den Berg and R. Sheombarsing, *Rigorous numerics for ODEs using Chebyshev series and domain decomposition*, J. Comput. Dyn. 8(3) (2021), 353–401, Section 2.1–2.2, Propositions 1–3 and Lemma 1, [DOI:10.3934/jcd.2021015](https://doi.org/10.3934/jcd.2021015).
