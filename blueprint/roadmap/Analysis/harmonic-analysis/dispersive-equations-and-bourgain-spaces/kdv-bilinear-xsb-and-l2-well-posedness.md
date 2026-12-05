# Bilinear $X^{s,b}$ estimate and $L^2$ well-posedness for KdV

The cubic dispersive resonance identity drives Bourgain's bilinear estimates for $\partial_x(u v)$ in $X^{s,b}$ and its periodic $Y^s$ refinement, yielding global well-posedness of the Korteweg–de Vries equation in $L^2(\mathbb{R})$ and $L^2(\mathbb{T})$.

Consider the Korteweg–de Vries (KdV) initial value problem

$$\partial_t u + \partial_x^3 u + u \partial_x u = 0, \qquad u(0, \cdot) = u_0,$$

for real-valued initial data $u_0$ on $M = \mathbb{R}$ or $M = \mathbb{T} = \mathbb{R}/\mathbb{Z}$ (on $\mathbb{T}$, assume zero spatial mean $\int_{\mathbb{T}} u_0(x)\,dx = 0$, to which general data reduce by a Galilean shift). Using the Airy dispersion relation $h(\xi) = 4\pi^2 \xi^3$, the algebraic resonance identity

$$(\xi_1 + \xi_2)^3 - \xi_1^3 - \xi_2^3 = 3 \xi_1 \xi_2 (\xi_1 + \xi_2)$$

forces the maximum of the three modulations $|\tau_j - h(\xi_j)|$ ($j = 1, 2, 3$ with $\xi_3 = \xi_1 + \xi_2$) to absorb the derivative in $\partial_x(uv)$.

1. **Euclidean bilinear estimate (Kenig–Ponce–Vega):** For every $s > -3/4$, there exists $b > 1/2$ such that

$$\|\partial_x(u v)\|_{X^{s, b-1}(\mathbb{R} \times \mathbb{R})} \le C_{s, b} \|u\|_{X^{s, b}(\mathbb{R} \times \mathbb{R})} \|v\|_{X^{s, b}(\mathbb{R} \times \mathbb{R})}.$$

2. **Periodic bilinear estimate (Bourgain):** On $\mathbb{T}$, define the space $Y^s$ and target space $Z^s$ for mean-zero functions by the norms

$$\|u\|_{Y^s} = \|u\|_{X^{s, 1/2}} + \left( \sum_{k \in \mathbb{Z}} \langle k \rangle^{2s} \left( \int_{\mathbb{R}} |\widetilde{u}(\tau, k)|\,d\tau \right)^2 \right)^{1/2},$$

$$\|F\|_{Z^s} = \|F\|_{X^{s, -1/2}} + \left( \sum_{k \in \mathbb{Z}} \langle k \rangle^{2s} \left( \int_{\mathbb{R}} \langle \tau - h(k) \rangle^{-1} |\widetilde{F}(\tau, k)|\,d\tau \right)^2 \right)^{1/2}.$$

Then for every $s \ge 0$ and mean-zero $u, v \in Y^s$ supported in $|t| \le 1$, $\|\partial_x(u v)\|_{Z^s} \le C_s \|u\|_{Y^s} \|v\|_{Y^s}$.

3. **Global well-posedness in $L^2$:** For every real $u_0 \in L^2(M)$ (mean-zero on $\mathbb{T}$), KdV is globally well-posed in $L^2(M)$, with local contraction time depending solely on $\|u_0\|_{L^2(M)}$ and global extension from $L^2$-norm conservation.

## Depends on

- [Bourgain Fourier restriction norm space $X^{s,b}$](bourgain-xsb-space.md)
- [Fourier solution of the Airy equation](../../partial-differential-equations/airy-equation-and-kato-smoothing/airy-solution.md)

## Proof depends on

- [Bourgain Fourier restriction norm space $X^{s,b}$](bourgain-xsb-space.md)
- [Embedding, Duhamel, and transference estimates in $X^{s,b}$ spaces](bourgain-xsb-embedding-and-duhamel-estimate.md)
- [Fourier solution of the Airy equation](../../partial-differential-equations/airy-equation-and-kato-smoothing/airy-solution.md)
- [Sharp Kato smoothing identity for Schwartz data](../../partial-differential-equations/airy-equation-and-kato-smoothing/integral-norm-deriv-airy-solution-sq-eq.md)

## Sources

- J. Bourgain, *Fourier transform restriction phenomena for certain lattice subsets and applications to nonlinear evolution equations, Part II: The KdV-equation*, Geom. Funct. Anal. 3(3) (1993), 209–262, Theorems 1 and 2, [DOI: 10.1007/bf01895688](https://doi.org/10.1007/bf01895688).
- C. E. Kenig, G. Ponce, and L. Vega, *A bilinear estimate with applications to the KdV equation*, J. Amer. Math. Soc. 9(2) (1996), 573–603, Theorems 1.1 and 1.3, [DOI: 10.1090/s0894-0347-96-00200-7](https://doi.org/10.1090/s0894-0347-96-00200-7).
