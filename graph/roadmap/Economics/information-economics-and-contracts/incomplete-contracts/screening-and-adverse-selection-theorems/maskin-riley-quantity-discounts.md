# Maskin–Riley optimal monopoly selling schemes

A monopolist facing buyers with private demand optimally sells through a nonlinear tariff whose marginal price exceeds marginal cost at every quantity bought except the largest, and the tariff exhibits quantity discounts when the information-rent term falls with type.

**Setting.** Use the [screening model](nonlinear-pricing-screening-model.md) with constant marginal cost $c(q)=\kappa q$, $\kappa\ge 0$, and $u$ satisfying $u_q>0$, $u_{qq}<0$, $u_{q\theta}>0$. Let $\Phi$ be the [virtual surplus](virtual-surplus-and-ironing.md) and assume that for each $\theta$ the function $q\mapsto\Phi(q,\theta)$ has a unique maximizer $q^*(\theta)$ on $[0,\infty)$ and that $q^*$ is nondecreasing. A selling scheme is a tariff $T:[0,\infty)\to\mathbb{R}\cup\{+\infty\}$ with $T(0)=0$; type $\theta$ buys a quantity maximizing $u(q,\theta)-T(q)$.

**Theorem (Maskin and Riley 1984).** The direct mechanism with allocation $q^*$ and transfers given by the envelope formula with $U(\underline\theta)=0$ is optimal, and it is implemented by the tariff $T(q)=t^*(\theta)$ for $q=q^*(\theta)$ and $T(q)=+\infty$ off the range of $q^*$ (other than $q=0$). On any interval of types where $q^*$ is continuous, strictly increasing and positive, $T$ is differentiable at quantities in the interior of the image of that interval. At an included endpoint of this image the formula denotes the derivative from within the image:

$$
T'(q^*(\theta))=u_q(q^*(\theta),\theta)=\kappa+\frac{1-F(\theta)}{f(\theta)}\,u_{q\theta}(q^*(\theta),\theta),
$$

so the marginal price exceeds $\kappa$ for $\theta<\overline\theta$ and equals $\kappa$ at $\theta=\overline\theta$. If moreover $\theta\mapsto\frac{1-F(\theta)}{f(\theta)}u_{q\theta}(q^*(\theta),\theta)$ is nonincreasing on that interval, the marginal price is nonincreasing in quantity there (quantity discounts).

## Depends on

- [One-dimensional nonlinear pricing screening model](nonlinear-pricing-screening-model.md)
- [Virtual surplus and ironing](virtual-surplus-and-ironing.md)

## Proof depends on

- [Virtual surplus and ironing](virtual-surplus-and-ironing.md)
- [Mussa–Rosen quality screening: no distortion at the top](mussa-rosen-no-distortion-at-top.md)

## Sources

- [Maskin and Riley (1984), Monopoly with Incomplete Information, RAND Journal of Economics 15, 171–196](https://doi.org/10.2307/2555674)
