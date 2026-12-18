# Lin-Ni-Takagi theorem on large-amplitude stationary solutions of a chemotaxis system

For the stationary chemotaxis problem reduced to $d\Delta u - u + u^p = 0$ with Neumann data, only $u \equiv 1$ exists for large $d$, while for small $d$ nonconstant mountain-pass solutions exist whose peak height divided by their mean tends to infinity as $d \to 0$.

Let $\Omega \subset \mathbb{R}^n$ be a bounded domain with smooth boundary, $1 < p < (n+2)/(n-2)$ ($1 < p < \infty$ if $n \le 2$), and $d > 0$. Consider $d\Delta u - u + u^p = 0$, $u > 0$ in $\Omega$, $\partial_\nu u = 0$ on $\partial\Omega$, to which the stationary Keller–Segel system with logarithmic sensitivity reduces, with energy $J_d(u) = \int_\Omega \left( \tfrac{d}{2}\lvert\nabla u\rvert^2 + \tfrac12 u^2 - \tfrac{1}{p+1}u_+^{p+1} \right) dx$.

**Theorem (Lin–Ni–Takagi 1988).** Under the hypotheses above there exist $0 < d_1 \le d_2$ such that for $d > d_2$ the only solution is $u \equiv 1$, and for $0 < d < d_1$ there is a nonconstant solution $u_d$ at the mountain-pass level with $J_d(u_d) \le Cd^{n/2}$, $\max_{\overline\Omega} u_d > 1$, and

$$
\lim_{d \to 0} \frac{\max_{\overline\Omega} u_d}{\lvert\Omega\rvert^{-1}\int_\Omega u_d\,dx} = \infty .
$$

Here $\max u_d > 1$ because $\int_\Omega (u_d^p - u_d) = 0$ for nonconstant solutions, and at a critical point $J_d(u_d) = \left( \tfrac12 - \tfrac{1}{p+1} \right)\int u_d^{p+1}$, so the mean of $u_d$ tends to zero. The peak height itself need not diverge: in one dimension the conserved energy gives $\max u_d < ((p+1)/2)^{1/(p-1)}$ uniformly in $d$. Large amplitude therefore means concentration relative to the mean.

## Depends on

None.

## Proof depends on

- [Mountain pass theorem](../../../../Analysis/convex-analysis-and-variations/mountain-pass-theorem/mountain-pass.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reduction of the stationary chemotaxis system to a scalar semilinear Neumann problem
2. A priori bounds and nonexistence of nonconstant solutions for large diffusion
3. Mountain-pass existence, the energy bound of order d^{n/2} and concentration relative to the mean

## Sources

- [C.-S. Lin, W.-M. Ni and I. Takagi, *Large amplitude stationary solutions to a chemotaxis system*, J. Differential Equations 72 (1988), 1-27](https://doi.org/10.1016/0022-0396(88)90147-7)
