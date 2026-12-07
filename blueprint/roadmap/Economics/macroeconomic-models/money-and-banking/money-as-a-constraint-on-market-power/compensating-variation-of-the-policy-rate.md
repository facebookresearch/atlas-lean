# Compensating variation of the policy rate

In the [payments economy with bankers and money](payments-economy-with-bankers-and-money.md), assume, as for [welfare with and without money](welfare-with-and-without-money.md), $v(x) = x$, $0 < \theta < 1$, $\underline\kappa > 0$ and $\varphi^{n*} < u'(0)$, and in
addition that $u$ is twice continuously differentiable. Let $w(\phi) = u(D(\phi)) - \kappa D(\phi)$ and $\epsilon(\phi) = \phi D'(\phi)/D(\phi)$, the elasticity of $D$. For $\iota \in [0, \bar\iota^*]$ let $\varphi^*(\iota) = (1 + \iota)\kappa/(1 + \theta\iota)$,
the effective price of good 1 in the [cashless limit](cashless-limit-of-the-payments-economy.md), so that $\varphi^*(0) = \kappa$, and let the compensating variation $\tau(\iota)$ be defined, as in the source, by

$$w(\kappa) = u\bigl((1 + \tau(\iota))D(\varphi^*(\iota))\bigr) - \kappa(1 + \tau(\iota))D(\varphi^*(\iota)) .$$

1. $\tau(\iota)$ is uniquely defined, and $1 + \tau(\iota) = D(\kappa)/D(\varphi^*(\iota))$. In particular $\tau(0) = 0$ and $\tau(\iota) > 0$ for $\iota > 0$.
2. *Proposition 5, exact form.* $\tau$ is differentiable, and

    $$\frac{d\ln(1 + \tau(\iota))}{d\iota} = -\frac{d\ln D(\varphi^*(\iota))}{d\iota} = -\epsilon(\varphi^*(\iota))\frac{1 - \theta}{(1 + \iota)(1 + \theta\iota)} .$$

3. At the Friedman rule, $\tau'(0) = -(1 - \theta)\epsilon(\kappa)$.

*Proof.*

- *Part 1.* The function $g(y) = u(y) - \kappa y$ is strictly concave with $g'(D(\kappa)) = 0$, so $D(\kappa)$ is its unique maximizer and $g(D(\kappa)) = w(\kappa)$ is its maximum. The defining
    equation says that $g$ at $(1 + \tau)D(\varphi^*(\iota))$ equals this maximum, so $(1 + \tau)D(\varphi^*(\iota)) = D(\kappa)$, where $D(\varphi^*(\iota)) > 0$ since $\varphi^*(\iota) \le \varphi^{n*} < u'(0)$. As $\varphi^*$
    is strictly increasing with $\varphi^*(0) = \kappa$ and $D$ is strictly decreasing, $\tau(0) = 0$ and $\tau(\iota) > 0$ for $\iota > 0$.

- *Part 2.* $D$ is differentiable with $D' = 1/u''(D) < 0$, and $\ln(1 + \tau(\iota)) = \ln D(\kappa) - \ln D(\varphi^*(\iota))$. By the chain rule, the derivative is $-\epsilon(\varphi^*)\,d\ln\varphi^*/d\iota$, and

    $$\frac{d\ln\varphi^*(\iota)}{d\iota} = \frac{1}{1 + \iota} - \frac{\theta}{1 + \theta\iota} = \frac{1 - \theta}{(1 + \iota)(1 + \theta\iota)} .$$

- *Part 3.* At $\iota = 0$, $1 + \tau = 1$, so $\tau'(0)$ equals the derivative of $\ln(1 + \tau)$ there, which is $-(1 - \theta)\epsilon(\kappa)$. $\square$

The source states Proposition 5 as $d\tau/d\iota = -d\ln D(\varphi^*)/d\iota$, approximately $-(1 - \theta)\epsilon$, deriving it from part 1 with first-order approximations for small
$\iota$ and then letting $\alpha \to 1$; this page states the exact identities, which give the source's expression at $\iota = 0$, and works with the cashless-limit price directly.
The differentiability of $u'$ is made explicit. The source's interpretation of $1 - \theta$ as a deposit spread is not stated here.

## Depends on

- [Welfare with and without money](welfare-with-and-without-money.md)
- [Cashless limit of the payments economy](cashless-limit-of-the-payments-economy.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
## Sources

- R. Lagos and S. Zhang, "The limits of onetary economics: on money as a constraint on market power", *Econometrica* 90(3):1177–1204, 2022, <https://doi.org/10.3982/ECTA17319>, Section 6, Proposition 5 and the preceding paragraph defining $\epsilon$ (printed p.1194), and the supplementary material, the proof of Proposition 5 (supplement pp.26–27).
