# Weighted Chebyshev Banach algebra l^1_nu

The space $\ell^1_\nu$ of geometrically decaying Chebyshev series coefficients with weight $\nu \ge 1$ and discrete Chebyshev convolution provides the sequence-space norm and product used to validate analytic nonlinear PDE profiles on $[-1, 1]$.

Let $\nu \ge 1$ be a real geometric decay parameter.

1. **Weighted Chebyshev sequence space:** The **weighted Chebyshev space** $\ell^1_\nu$ consists of all real (or complex) sequences $a = (a_k)_{k \ge 0}$ with finite norm

$$
\|a\|_{\ell^1_\nu} := |a_0| + 2 \sum_{k=1}^\infty |a_k| \, \nu^k < \infty,
$$

identifying $a$ with the Chebyshev series $u(x) = a_0 + 2 \sum_{k=1}^\infty a_k T_k(x)$ on $x \in [-1, 1]$ (where $T_k(\cos\theta) = \cos(k\theta)$ and we extend symmetrically by $a_{-k} := a_k$ for $k \ge 1$, so that $\|a\|_{\ell^1_\nu} = \sum_{k \in \mathbb{Z}} |a_{|k|}| \nu^{|k|}$).

2. **Discrete Chebyshev convolution:** Given $a, b \in \ell^1_\nu$, their **Chebyshev convolution product** $a * b$ is defined by

$$
(a * b)_k := \sum_{\substack{k_1 + k_2 = k \\ k_1, k_2 \in \mathbb{Z}}} a_{|k_1|} b_{|k_2|} \qquad (k \ge 0).
$$

## Remarks

Using the identity $T_{|k_1|}(x) T_{|k_2|}(x) = \frac{1}{2}(T_{|k_1+k_2|}(x) + T_{|k_1-k_2|}(x))$ and $\nu^{|k_1+k_2|} \le \nu^{|k_1|}\nu^{|k_2|}$, $(\ell^1_\nu, *, \|\cdot\|_{\ell^1_\nu})$ is a unital commutative Banach algebra satisfying $\|a * b\|_{\ell^1_\nu} \le \|a\|_{\ell^1_\nu} \|b\|_{\ell^1_\nu}$ and $\|u\|_{C^0([-1, 1])} \le \|a\|_{\ell^1_\nu}$, and for $\nu > 1$ every $a \in \ell^1_\nu$ represents a function analytic on the Bernstein ellipse $E_\nu$ (Lessard and Reinhardt 2014, Section 2).

## Depends on

- [Chebyshev coefficients of analytic functions](../../approximation-theory/chebyshev-series-and-interpolation/norm-cheb-coeff-le-of-analytic.md)
- [Bernstein ellipse](../../approximation-theory/chebyshev-series-and-interpolation/bernstein-ellipse.md)

## Proof depends on

None.

## Sources

- J.-P. Lessard and C. Reinhardt, *Rigorous numerics for nonlinear differential equations using Chebyshev series*, SIAM J. Numer. Anal. 52(1) (2014), 1–22, Section 2, [DOI:10.1137/13090883x](https://doi.org/10.1137/13090883x).
- J. B. van den Berg and J.-P. Lessard, *Rigorous numerics in dynamics*, Notices Amer. Math. Soc. 62(9) (2015), 1057–1061, [DOI:10.1090/noti1276](https://doi.org/10.1090/noti1276).
