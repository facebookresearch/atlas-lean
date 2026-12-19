# Mussa–Rosen quality screening: no distortion at the top

A monopolist selling quality to buyers with privately known taste offers a menu in which only the highest type receives its efficient quality; every other served type gets less than efficient quality, and low types may be excluded altogether.

**Setting.** Use the [one-dimensional nonlinear pricing screening model](nonlinear-pricing-screening-model.md) with $u(q,\theta)=\theta q$, types $\theta\in[\underline\theta,\overline\theta]$ with $0<\underline\theta<\overline\theta$, and a cost $c$ that is twice continuously differentiable and strictly convex with $c(0)=c'(0)=0$ and $c'(q)\to\infty$ as $q\to\infty$. Assume the distribution is regular: the [virtual valuation](virtual-surplus-and-ironing.md) $\psi(\theta)=\theta-\frac{1-F(\theta)}{f(\theta)}$ is nondecreasing. The efficient quality $q^{FB}(\theta)>0$ solves $c'(q^{FB}(\theta))=\theta$.

**Theorem (Mussa and Rosen 1978).** An optimal incentive-compatible, individually rational mechanism is given by $q^*(\theta)=0$ if $\psi(\theta)\le 0$ and by $c'(q^*(\theta))=\psi(\theta)$ otherwise, with

$$
t^*(\theta)=\theta q^*(\theta)-\int_{\underline\theta}^{\theta}q^*(s)\,ds,
$$

and every optimal mechanism has the allocation $q^*$ for almost every type. Consequently:

- $q^*(\overline\theta)=q^{FB}(\overline\theta)$ (no distortion at the top);
- $q^*(\theta)<q^{FB}(\theta)$ for every $\theta<\overline\theta$;
- the excluded set $\{\theta:q^*(\theta)=0\}$ is the interval of types with $\psi(\theta)\le 0$, which is nonempty if and only if $\underline\theta f(\underline\theta)\le 1$.

## Depends on

- [One-dimensional nonlinear pricing screening model](nonlinear-pricing-screening-model.md)
- [Virtual surplus and ironing](virtual-surplus-and-ironing.md)

## Proof depends on

- [One-dimensional nonlinear pricing screening model](nonlinear-pricing-screening-model.md)
- [Virtual surplus and ironing](virtual-surplus-and-ironing.md)

## Sources

- [Mussa and Rosen (1978), Monopoly and product quality, Journal of Economic Theory 18, 301–317](https://doi.org/10.1016/0022-0531(78)90085-6)
