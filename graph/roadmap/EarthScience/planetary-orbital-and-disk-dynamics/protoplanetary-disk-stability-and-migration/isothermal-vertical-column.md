# Scale height and column density of an isothermal disk

At radius $R>0$ about a point mass $M>0$ let $\Omega_K=\sqrt{GM/R^3}$, where $G>0$ is the gravitational constant. Use the thin-disk approximation with vertical acceleration $-\Omega_K^2 z$ and no disk self-gravity. The gas pressure is $P=c_s^2\rho$, with sound speed $c_s>0$ independent of height $z$.

If the differentiable density $\rho:\mathbb R\to(0,\infty)$ is in hydrostatic balance $P'(z)=-\rho(z)\Omega_K^2 z$, then for scale height $H=c_s/\Omega_K$,

$$
\rho(z)=\rho(0)\exp\!\left(-\frac{z^2}{2H^2}\right),\qquad
\Sigma=\int_{-\infty}^{\infty}\rho(z)\,dz=\sqrt{2\pi}\,H\rho(0).
$$

Here $\Sigma$ is the mass per unit disk area in this linear-gravity model.

## Depends on

- [Circular-orbit speed](../../../Physics/classical-mechanics/gravitation-and-orbits/kepler-s-third-law-for-circular-orbits/kepler-circular-speed.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Gaussian integral](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)

## Sources

- [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1 (2022), §II, (1), p. 2; §II.A, (3)–(10), pp. 2–3; $H=h$][armitage2022diskv1].

[armitage2022diskv1]: https://arxiv.org/abs/2201.07262v1
