
# Differential positive sorting solves the assignment equations

In the [assignment economy with large firms](assignment-economy-with-large-firms.md), let $H_w$ and $H_f$ have continuous positive densities $h_w$ on $[\underline x, \bar x]$ and $h_f$ on $[\underline y, \bar y]$, with $\underline y > 0$. Let $I = (x_0, \bar x)$ with $\underline x \le x_0$, and let $\mu$, $\theta$ and $w$ satisfy the hypotheses of [the local necessity result](differential-sorting-requires-cross-margin-complementarity.md) on $I$. Assume also that $\mu$ is strictly increasing with $\mu(I) \subset (\underline y, \bar y)$ and $\mu(x) \to \bar y$ as $x \to \bar x$, and that the workers above each $x \in I$ are exactly those hired by the firms above $\mu(x)$:

$$H_w\bigl((x, \bar x]\bigr) = \int_{\mu(x)}^{\bar y} \theta\bigl(\mu^{-1}(\tilde y)\bigr)\, h_f(\tilde y)\, d\tilde y \qquad (x \in I).$$

Then for every $x \in I$, with $H(x) = h_w(x)/h_f(\mu(x))$ and the derivatives of $F$ evaluated at $(x, \mu(x), \theta(x), 1)$,

$$\mu'(x) = \frac{H(x)}{\theta(x)}, \qquad \theta'(x) = \frac{H(x)\, F_{23} - F_{14}}{F_{34}}, \qquad w'(x) = \frac{F_1}{\theta(x)}.$$

## Depends on

- [Assignment economy with large firms](assignment-economy-with-large-firms.md)
- [Differential sorting requires cross-margin complementarity](differential-sorting-requires-cross-margin-complementarity.md)

## Proof depends on

- [Differential sorting requires cross-margin complementarity](differential-sorting-requires-cross-margin-complementarity.md): the first-order conditions, their derivatives and the translation from $f$ to $F$ in its proof.
- Mathlib (pinned), `intervalIntegral.integral_hasDerivAt_left` in `Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`: the derivative of an integral in its lower limit.

*Assignment.* The integrand $\tilde y \mapsto \theta(\mu^{-1}(\tilde y))\, h_f(\tilde y)$ is continuous on $\mu(I)$, since $\mu^{-1}$ is continuous there. Differentiating both sides in $x$ gives

$$-h_w(x) = -\theta(x)\, h_f(\mu(x))\, \mu'(x),$$

and $h_f > 0$ and $\theta > 0$ give $\mu' = H/\theta$.

*Wage.* From the first-order condition $f_x = \theta w'$ and $F_1 = f_x$.

*Intensity.* The derivative of the first-order condition $f_\theta = w$ is $f_{x\theta} - w' = -\mu' f_{y\theta} - \theta' f_{\theta\theta}$. In terms of $F$, with $w' = F_1/\theta$ and $F_1 = \theta F_{13} + F_{14}$, this reads

$$\theta' F_{33} = -\mu' F_{23} + \frac{F_{14}}{\theta}.$$

Since $F_{34} = -\theta F_{33} > 0$, dividing by $F_{33} = -F_{34}/\theta$ and substituting $\mu' = H/\theta$ gives the formula for $\theta'$.

## Sources
- J. Eeckhout and P. Kircher, "Assortative matching with large firms", *Econometrica* 86(1):85–132, 2018, <https://doi.org/10.3982/ECTA14450> (version read: the authors' accepted manuscript in the University of Edinburgh repository; its numbering may differ from the journal article): Section 3.2, Proposition 2 for positive assortative matching, the system (14), and its proof. This page states the market clearing that the proof differentiates as a hypothesis and writes the derivation of $\theta'$ in full. The negative-assortative system (15) and the boundary conditions that select a solution are not stated here.
