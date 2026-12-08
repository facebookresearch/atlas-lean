# Limiting sector and non-logarithmic utility

In the setting of [aggregate balanced growth with structural change](aggregate-balanced-growth-with-structural-change.md), with $\varepsilon \ne 1$, let
$\psi = (\theta - 1)(\gamma_m - \bar\gamma)$ be the time-varying term of the Euler equation there. The page assumes that the consumption-sector growth rate $\gamma_l$, with $l \ne m$, is the
unique minimum of $\{\gamma_i\}$ over all sectors, $m$ included, when $\varepsilon < 1$, or the unique maximum when $\varepsilon > 1$.

1. The term evolves by

    $$\dot\psi = (\theta - 1)(1 - \varepsilon)\sum_{i=1}^m\frac{x_i}{X}(\gamma_i - \bar\gamma)^2 .$$

2. $x_l/X \to 1$ and $\bar\gamma \to \gamma_l$, so $\psi \to (\theta - 1)(\gamma_m - \gamma_l)$.

*Proof.* Part 1 is $\dot\psi = -(\theta - 1)\dot{\bar\gamma}$ with the formula for $\dot{\bar\gamma}$ on the linked page. For part 2,

$$\frac{x_i}{x_l} = \Bigl(\frac{\omega_i}{\omega_l}\Bigr)^\varepsilon\Bigl(\frac{A_l}{A_i}\Bigr)^{1-\varepsilon},\qquad \frac{d}{dt}\ln\frac{x_i}{x_l} = (1 - \varepsilon)(\gamma_l - \gamma_i) .$$

For every $i \ne l$ this is negative under either hypothesis, so $x_i/x_l \to 0$ and $x_l/X = (1 + \sum_{i\ne l}x_i/x_l)^{-1} \to 1$. Then $\bar\gamma = \sum_i(x_i/X)\gamma_i \to \gamma_l$. $\square$

The source states part 1 as its equation (27) and part 2 in the discussion around it. It also states that with $\theta \ne 1$ the economy converges to an
asymptotic steady state with the growth rate of the $\theta = 1$ economy; that convergence claim is not stated here. The proof is this page's own.

## Depends on

- [Aggregate balanced growth with structural change](aggregate-balanced-growth-with-structural-change.md)

## Proof depends on

None.

## Sources

- L. R. Ngai and C. A. Pissarides, "Structural change in a multisector model of growth", *American Economic Review* 97(1):429–443, 2007, <https://doi.org/10.1257/000282807780323460>, Section 3, equation (27) and the preceding paragraph.
