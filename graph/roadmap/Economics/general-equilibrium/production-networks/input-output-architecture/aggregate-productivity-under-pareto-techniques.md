# Aggregate productivity under Pareto techniques

Let $\varepsilon > 1$, $0 < \alpha < 1$, $m > 0$ and $\zeta > \varepsilon - 1$. Let the efficiencies $q$ have the Fréchet distribution $F(q) = e^{-\theta q^{-\zeta}}$ with $\theta = (m\Gamma(1-\alpha))^{1/(1-\alpha)}$, as in [Fréchet distribution of efficiencies](frechet-distribution-of-efficiencies.md). Let

$$Q = \bigl(\int_0^\infty q^{\varepsilon-1}\,dF(q)\bigr)^{1/(\varepsilon-1)},$$

and suppose $C = QL$, as in [efficiencies in stable equilibria](efficiencies-in-stable-equilibria.md).

**Theorem.**

1. aggregate productivity is

    $$Q = \theta^{1/\zeta}\,\Gamma\bigl(1 - \tfrac{\varepsilon-1}{\zeta}\bigr)^{1/(\varepsilon-1)},$$

    and hence

    $$C = \Bigl[\Gamma\bigl(1 - \tfrac{\varepsilon-1}{\zeta}\bigr)^{\zeta/(\varepsilon-1)}\,\Gamma(1-\alpha)^{1/(1-\alpha)}\,m^{1/(1-\alpha)}\Bigr]^{1/\zeta}L.$$

2. For any supply chain with productivities $z_n$, dividing every $z_n$ by $\delta > 0$ divides its efficiency $\prod_nz_n^{\alpha^n}$ by $\delta^{1/(1-\alpha)}$, whenever $\sum_n\alpha^n|\log z_n| < \infty$.

**Proof.**

1. Under $F$, the variable $t = \theta q^{-\zeta}$ is standard exponential: $\Pr(t > s) = \Pr(q < (\theta/s)^{1/\zeta}) = e^{-s}$. Then

    $$q^{\varepsilon-1} = \theta^{(\varepsilon-1)/\zeta}t^{-(\varepsilon-1)/\zeta},$$

    and

    $$\int q^{\varepsilon-1}\,dF = \theta^{(\varepsilon-1)/\zeta}\int_0^\infty t^{-(\varepsilon-1)/\zeta}e^{-t}\,dt = \theta^{(\varepsilon-1)/\zeta}\,\Gamma\bigl(1 - \tfrac{\varepsilon-1}{\zeta}\bigr).$$

    This is finite because $(\varepsilon-1)/\zeta < 1$. Taking the $1/(\varepsilon-1)$ power gives $Q$. Substituting $\theta^{1/\zeta} = (m\Gamma(1-\alpha))^{1/((1-\alpha)\zeta)}$ into $C = QL$ gives the formula.

2. Since $\sum_n\alpha^n = 1/(1-\alpha)$,

    $$\sum_n\alpha^n\log(z_n/\delta) = \sum_n\alpha^n\log z_n - \frac{\log\delta}{1-\alpha}.$$

    ∎

So with an iceberg cost $\delta$ on every shipment, $d\ln Q/d\ln\delta = -1/(1-\alpha)$, the input-output multiplier.

## Depends on

- [Efficiencies in stable equilibria](efficiencies-in-stable-equilibria.md)
- [Fréchet distribution of efficiencies](frechet-distribution-of-efficiencies.md)

## Proof depends on

None.

## Sources

- E. Oberfield, "A theory of input–output architecture", *Econometrica* 86(2):559–589, 2018, <https://doi.org/10.3982/ECTA10731>: Section 4.5, aggregate output and equation (16); Section 4.6, the iceberg-cost identification of $\alpha$. Pages 585–586.
