# Bourgain–Brezis–Mironescu local limit theorem

As a radial mollifier family $\rho_n$ concentrates at the origin, the nonlocal $\rho_n$-weighted difference-quotient energies converge to $K_{p,d}\|\nabla u\|_{L^p(\Omega)}^p$ and characterize $W^{1,p}(\Omega)$ for $1 < p < \infty$.

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded open domain with smooth (or Lipschitz) boundary, and let $1 \le p < \infty$. Let $\{\rho_n\}_{n \ge 1}$ be a sequence of nonnegative radial measurable functions on $\mathbb{R}^d$ satisfying

$$
\int_{\mathbb{R}^d} \rho_n(|h|)\,dh = 1 \quad \forall n \ge 1, \qquad \lim_{n \to \infty} \int_{|h| > \eta} \rho_n(|h|)\,dh = 0 \quad \forall \eta > 0.
$$

Define the directional-average constant

$$
K_{p,d} = \frac{1}{\omega_{d-1}} \int_{\mathbb{S}^{d-1}} |e_1 \cdot \sigma|^p \,d\mathcal{H}^{d-1}(\sigma), \qquad \omega_{d-1} = \mathcal{H}^{d-1}(\mathbb{S}^{d-1}) = \frac{2\pi^{d/2}}{\Gamma(d/2)}
$$

(in particular, $K_{2,d} = 1/d$).

**(1) Direct limit.** For every $u \in W^{1,p}(\Omega)$,

$$
\lim_{n \to \infty} \int_\Omega \int_\Omega \frac{|u(x) - u(y)|^p}{|x - y|^p} \rho_n(|x - y|) \,dx\,dy = K_{p,d} \int_\Omega |\nabla u(x)|^p \,dx.
$$

**(2) Sobolev characterization.** Assume in addition that each $\rho_n$ is radially nonincreasing when $d = 1$ (for $d \ge 2$, monotonicity is unnecessary by Ponce 2004). If $1 < p < \infty$, $u \in L^p(\Omega)$, and

$$
\liminf_{n \to \infty} \int_\Omega \int_\Omega \frac{|u(x) - u(y)|^p}{|x - y|^p} \rho_n(|x - y|) \,dx\,dy < \infty,
$$

then $u \in W^{1,p}(\Omega)$. When $p = 1$ under the same liminf finiteness condition, $u \in BV(\Omega)$.

**(3) Fractional $s \to 1^-$ corollary.** Choosing the radial kernel

$$
\rho_s(h) = \frac{p(1-s)}{\omega_{d-1}} |h|^{-d + p(1-s)} \mathbf{1}_{|h|<1}
$$

yields, for every $u \in W^{1,p}(\Omega)$,

$$
\lim_{s \to 1^-} (1 - s) [u]_{W^{s,p}(\Omega)}^p = \frac{\omega_{d-1} K_{p,d}}{p} \int_\Omega |\nabla u(x)|^p \,dx.
$$

## Depends on

- [Fractional Sobolev–Slobodeckij spaces](fractional-sobolev-slobodeckij-spaces.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

- [Fractional Sobolev–Slobodeckij spaces](fractional-sobolev-slobodeckij-spaces.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak partial derivative on an open set](../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)

## Sources

- [H. Brezis, *How to recognize constant functions. Connections with Sobolev spaces*, Russian Math. Surveys 57(4) (2002), 693–708](https://doi.org/10.1070/rm2002v057n04abeh000533), Theorem 2, Remark 7, Corollary 4, and equation (44) (exposing J. Bourgain, H. Brezis and P. Mironescu, *Another look at Sobolev spaces*, IOS Press, 2001, pp. 439–455).
- [A. C. Ponce, *A new approach to Sobolev spaces and connections to $\Gamma$-convergence*, Calc. Var. Partial Differential Equations 19(3) (2004), 229–255](https://doi.org/10.1007/s00526-003-0195-z), Theorem 1.2.
- [A. C. Ponce, *An estimate in the spirit of Poincaré's inequality*, J. Eur. Math. Soc. 6(1) (2004), 1–15](https://doi.org/10.4171/jems/1), Theorem 1.1.
- [E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*, Bull. Sci. Math. 136(5) (2012), 521–573](https://doi.org/10.1016/j.bulsci.2011.12.004), Section 4.
