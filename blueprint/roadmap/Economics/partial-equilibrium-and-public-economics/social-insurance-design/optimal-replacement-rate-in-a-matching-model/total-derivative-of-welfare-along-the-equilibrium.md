# Total derivative of welfare along the equilibrium

In the [generic matching model with unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/generic-matching-model-with-unemployment-insurance.md), let $\Delta U^*$ be a utility gain from work at which the
equilibrium tightness $\theta(\cdot)$ is differentiable, and suppose that social welfare $SW$, as a function of $(\theta, \Delta U)$ on an open subset of
$\mathbb{R}^2$, has a [Fréchet derivative](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) at $(\theta^*, \Delta U^*)$, where $\theta^* = \theta(\Delta U^*)$. Write $\partial SW/\partial\theta$
and $\partial SW/\partial \Delta U$ for the derivatives at $\theta^*$ and $\Delta U^*$ of the partial maps $\theta \mapsto SW(\theta, \Delta U^*)$ and $\Delta U \mapsto SW(\theta^*, \Delta U)$. Then
$\Delta U \mapsto SW(\theta(\Delta U), \Delta U)$ is differentiable at $\Delta U^*$, with

$$\frac{d}{d\Delta U}\,SW(\theta(\Delta U), \Delta U)\Big|_{\Delta U^*} = \frac{\partial SW}{\partial \Delta U} + \frac{\partial SW}{\partial\theta}\,\theta'(\Delta U^*).$$

Proof: let $D$ be the derivative of $SW$ at $(\theta^*, \Delta U^*)$, a linear map $\mathbb{R}^2 \to \mathbb{R}$, so that

$$SW(\theta^* + a, \Delta U^* + b) - SW(\theta^*, \Delta U^*) = D(a, b) + o(|a| + |b|).$$

Taking $b = 0$ shows that the partial map in $\theta$ has derivative $D(1, 0)$
at $\theta^*$, and taking $a = 0$ that the partial map in $\Delta U$ has derivative $D(0, 1)$ at $\Delta U^*$; by the
[uniqueness of the derivative](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/uniqueness-of-the-derivative.md), $D(1, 0) = \partial SW/\partial\theta$ and $D(0, 1) = \partial SW/\partial\Delta U$. Now take
$a = \theta(\Delta U^* + h) - \theta^*$ and $b = h$. Since $\theta$ is differentiable at $\Delta U^*$, $a = \theta'(\Delta U^*)\,h + o(h)$, so $|a| + |b| = O(|h|)$ and

$$SW(\theta(\Delta U^* + h), \Delta U^* + h) - SW(\theta^*, \Delta U^*) = \big(\theta'(\Delta U^*)\,D(1, 0) + D(0, 1)\big)h + o(h).$$

## Depends on

- [The generic matching model with unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/generic-matching-model-with-unemployment-insurance.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Uniqueness of the derivative](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/uniqueness-of-the-derivative.md)

## Sources

- Camille Landais, Pascal Michaillat and Emmanuel Saez, "A Macroeconomic Approach to Optimal Unemployment Insurance: Theory", *American Economic Journal: Economic Policy* 10(2) (2018), 152–181, <https://doi.org/10.1257/pol.20150088>, Section III, proof of Proposition 3 (the total derivative

    $$dSW/d\Delta U = \partial SW/\partial\Delta U + (\partial SW/\partial\theta)(d\theta/d\Delta U)$$

    ). The
    joint differentiability of $SW$ at the point is stated as a hypothesis.
    Source version: the authors' accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 88304, <https://eprints.lse.ac.uk/88304/>; the section, proposition and equation locators above were read there.
