# Bound for the Arakelov form in the cusp charts of a Belyi cover

This node is still to be broken down. Let $\pi \colon Y \to X(2)$ be a
[Belyi cover](../belyi-cover-of-x2.md) with $Y$ of positive genus $g$, let $y$ be a cusp of $Y$ with
cusp chart $w_y \colon V_y \to B(0, 1)$, and write the
[Arakelov $(1,1)$-form](../../arakelov-invariants-of-curves/arakelov-green-function.md) of $Y$ on $V_y$ as $\mu = i F_y \,
dw_y \, d\overline{w_y}$. Then $F_y$ is subharmonic on $V_y$ and

$$0 \le F_y \le \frac{128 \exp(3\pi) (\deg \pi)^4}{\pi^2 g}.$$

## Depends on

- [Belyi covers of the modular curve $X(2)$](../belyi-cover-of-x2.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../arakelov-invariants-of-curves/arakelov-green-function.md)

## Proof depends on

- [Bound for the Arakelov form of a Belyi cover in the hyperbolic metric](../green-functions-and-the-jorgenson-kramer-bound/jorgenson-kramer-bound.md)

The other inputs are listed under Expansion.
- [Hyperbolic area in a Belyi cusp chart](hyperbolic-area-in-a-belyi-cusp-chart.md)
- [Arakelov density in a punctured Belyi cusp chart](arakelov-density-in-a-punctured-belyi-cusp-chart.md)
- [Height and radius bounds on the outer cusp annulus](height-and-radius-bounds-on-the-outer-cusp-annulus.md)
- [Maximum-principle reduction to the outer cusp annulus](maximum-principle-reduction-to-the-outer-cusp-annulus.md)

## Expansion

The punctured-chart area identity gives the formula for $F_y$ in terms of the hyperbolic density. On the outer cusp annulus, the height and radius bounds, together with the hyperbolic estimate, give the stated constant. The maximum-principle reduction carries that bound to the full chart once subharmonicity at and away from the cusp is supplied. This subharmonicity remains a separate input: Proposition 3.4.3 (p. 109) cites Jorgenson and Kramer (2004, p. 8) and refers also to Bruin (2010, p. 58). The existing hyperbolic bound also remains a planned input.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, Lemma 3.4.2, p. 108, and Proposition 3.4.3, pp. 109–110.
