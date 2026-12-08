# Compensating variation of the policy rate

In the [payments economy with bankers and money](payments-economy-with-bankers-and-money.md), assume, as for [welfare with and without money](welfare-with-and-without-money.md), $v(x) = x$, $0 < \theta < 1$, $\underline\kappa > 0$ and $\varphi^{n*} < u'(0)$, and in
addition that $u$ is twice continuously differentiable. Let $w(\phi) = u(D(\phi)) - \kappa D(\phi)$ and $\epsilon(\phi) = \phi D'(\phi)/D(\phi)$, the elasticity of $D$. For $\iota \in [0, \bar\iota^*]$ let $\varphi^*(\iota) = (1 + \iota)\kappa/(1 + \theta\iota)$,
the effective price of good 1 in the [cashless limit](cashless-limit-of-the-payments-economy.md), so that $\varphi^*(0) = \kappa$, and let the compensating variation $\tau(\iota)$ be defined, as in the source, by

$$w(\kappa) = u\bigl((1 + \tau(\iota))D(\varphi^*(\iota))\bigr) - \kappa(1 + \tau(\iota))D(\varphi^*(\iota)) .$$

1. $1 + \tau(\iota) = D(\kappa)/D(\varphi^*(\iota))$.
2. *Proposition 5.* $\dfrac{d\tau(\iota)}{d\iota} = -\dfrac{d\ln D(\varphi^*(\iota))}{d\iota} \approx -(1 - \theta)\epsilon$ for small $\iota$, where $\epsilon$ is the price elasticity of demand for good 1 at the effective price.

The source derives Proposition 5 from part 1 with first-order approximations for small $\iota$ and then lets $\alpha \to 1$. The source's interpretation of $1 - \theta$ as a deposit spread is not stated here.

## Depends on

- [Welfare with and without money](welfare-with-and-without-money.md)
- [Cashless limit of the payments economy](cashless-limit-of-the-payments-economy.md)

## Proof depends on

None.
## Sources

- R. Lagos and S. Zhang, "The limits of onetary economics: on money as a constraint on market power", *Econometrica* 90(3):1177–1204, 2022, <https://doi.org/10.3982/ECTA17319>, Section 6, Proposition 5 and the preceding paragraph defining $\epsilon$ (printed p.1194), and the supplementary material, the proof of Proposition 5 (supplement pp.26–27).
