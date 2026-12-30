# Signed measure of a complex cycle and smooth metrized line bundles

Let $X$ be a reduced, irreducible, separated scheme of finite type over $\mathbb C$. Let $Y$
be a cycle of dimension $d \ge 0$ on $X$, and let $\bar L_1,\dots,\bar L_d$ be algebraic line
bundles on $X$ with smooth metrics on their analytifications. Use the
[first Chern forms](first-chern-form-on-a-complex-variety.md) $C(\bar L_j)$ of Burgos Gil,
Philippon and Sombra.

For a closed subvariety $W$ of dimension $d$, use their normalization of the integration
current: on a compactly supported smooth form $\omega$ of degree $2d$ on $X^{\mathrm{an}}$,

$$\delta_W(\omega) = \frac{1}{(2\pi i)^d}\int_{W^{\mathrm{an}}} \omega.$$

For $Y = \sum_a n_a [W_a]$, a finite sum with integer coefficients, put
$\delta_Y = \sum_a n_a\delta_{W_a}$. Then

$$C(\bar L_1) \wedge \cdots \wedge C(\bar L_d) \wedge \delta_Y$$

is a signed measure on $X^{\mathrm{an}}$, meaning a difference of two nonnegative measures.
For $d=0$ the empty product of forms is $1$. The measure is nonnegative if all $n_a \ge 0$
and every $\bar L_j$ is semipositive. Here semipositivity
means that for every holomorphic map $f$ from the closed unit disc $D \subset \mathbb C$ to
$X^{\mathrm{an}}$,

$$\frac{1}{2\pi i}\int_D f^* C(\bar L_j) \ge 0.$$

## Depends on

- [First Chern form of a smooth metric on a complex variety](first-chern-form-on-a-complex-variety.md),
  for smooth forms, metrics and the convention for $C$
- [Currents of integration and the support theorems](../../birational-geometry/l2-extension-and-currents/currents-of-integration.md),
  for integration over the regular locus in an ambient complex manifold, before the factor
  $(2\pi i)^{-d}$

## Proof depends on

- [Currents of integration and the support theorems](../../birational-geometry/l2-extension-and-currents/currents-of-integration.md),
  for local finiteness of volume and positivity of the unscaled integration current

## Expansion

Separate the action on test functions in an ambient chart from the passage to a measure on
$X^{\mathrm{an}}$. Account for independence of the extensions of the test forms, and for the
positivity assertion under the disc test. Identifying the total mass with an intersection
number is a separate question.

## Sources

- J. I. Burgos Gil, P. Philippon and M. Sombra, *Arithmetic geometry of toric varieties. Metrics,
  measures and heights*, Astérisque 360 (2014), [arXiv:1105.5584v3](https://arxiv.org/abs/1105.5584v3):
  conventions, p. 13; §1.1, Definition 1.1.1 and the first Chern form, p. 16; Definition 1.1.3
  and the paragraph between Example 1.1.4 and Remark 1.1.5, p. 17.
