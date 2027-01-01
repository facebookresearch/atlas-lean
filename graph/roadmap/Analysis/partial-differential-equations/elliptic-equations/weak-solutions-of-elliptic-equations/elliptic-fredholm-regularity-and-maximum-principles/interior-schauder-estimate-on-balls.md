# Interior Schauder estimate on balls

Let $n \ge 1$, $0 < \alpha < 1$, $\theta > 0$ and $\Lambda > 0$. Let $B = B_R(x_0) \subset \mathbb R^n$ be an open ball of radius $R \le 1$, and let $L$ be a [uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md) on $B$,

$$
L u = - \sum_{i,j} a^{ij} u_{x_i x_j} + \sum_i b^i u_{x_i} + c u ,
$$

with ellipticity constant $\theta$ and with $\|g\|_B + [g]_{\alpha; B} \le \Lambda$ for every coefficient $g$ of $L$. Here $\|g\|_B$ is the supremum of $|g|$ and $[g]_{\alpha; B}$ the least Hölder constant of $g$ on $B$.

There is a constant $C = C(n, \alpha, \theta, \Lambda)$ with the following property. Let $u \in C^2(B)$ be bounded, with second derivatives that satisfy a Hölder condition with exponent $\alpha$ on every compact subset of $B$, and let $f = L u$ satisfy $\|f\|_B + [f]_{\alpha; B} < \infty$. Then, with $B' = B_{R/2}(x_0)$,

$$
R \|D u\|_{B'} + R^2 \|D^2 u\|_{B'} + R^{2 + \alpha} [D^2 u]_{\alpha; B'} \le C \bigl( \|u\|_B + R^2 \|f\|_B + R^{2 + \alpha} [f]_{\alpha; B} \bigr) .
$$

No sign of $c$ is assumed.

## Depends on

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md)
- [Hölder space $C^{r,\alpha}(\mathbb{R}^n)$](../../../../function-spaces/sobolev-embedding-theorem/mem-holder.md), for Hölder continuity

## Proof depends on

- [Interpolation inequality for second-order Hölder norms on balls](interpolation-inequality-for-hoelder-norms-on-balls.md)
- [Hölder estimate for the second derivatives by a constant-coefficient elliptic operator](hoelder-estimate-for-second-derivatives-constant-coefficients.md)

## Expansion

A good expansion gives a page for the estimate on a small ball by its value on a larger one, obtained by freezing the leading coefficients at the centre, and a page for the absorption of the highest seminorm by a supremum over all balls of bounded size.

## Sources

- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001, <https://doi.org/10.1007/978-3-642-61798-0>, Chapter 6, Theorem 6.2, p. 90 (not read; unverified), for the interior Schauder estimate.

The main result is derived here.
