# Transform identity for the root of Lundberg's equation

In the setting of the [time to ruin](time-to-ruin-and-its-laplace-transform.md), let $\delta > 0$, let $\rho = \rho(\delta)$ be the [positive root of Lundberg's fundamental equation](roots-of-lundberg-s-fundamental-equation.md), and write $p^{n*}$ for the $n$-fold convolution of the claim density $p$. Let $f \colon [0, \infty) \to [0, \infty)$ be measurable with $\int_0^\infty e^{-st} f(t)\, dt < \infty$ for every $s > 0$, and define

$$g(t) = c\, e^{-\lambda t} f(ct) + \sum_{n=1}^\infty \frac{\lambda^n t^{n-1} e^{-\lambda t}}{n!} \int_0^{ct} y\, p^{n*}(ct - y)\, f(y)\, dy, \qquad t > 0.$$

Then

$$\int_0^\infty e^{-\rho t} f(t)\, dt = \int_0^\infty e^{-\delta t} g(t)\, dt.$$

So the inverse Laplace transform, with respect to $\delta$, of $\tilde f(\rho(\delta))$ is $g$.

## Depends on

- [Time to ruin and its Laplace transform](time-to-ruin-and-its-laplace-transform.md): the model parameters and $p$.
- [Roots of Lundberg's fundamental equation](roots-of-lundberg-s-fundamental-equation.md): $\rho(\delta)$.

## Proof depends on

- [Series for the exponential of the root of Lundberg's equation](series-for-the-exponential-of-the-root-of-lundberg-s-equation.md): multiplying the series for $e^{-\rho t}$ by $f(t)$, integrating over $t$, exchanging the sum and the integrals (Tonelli's theorem, as every term is nonnegative), and substituting $x + t = cr$ gives the identity.

## Sources

- D. C. M. Dickson and G. E. Willmot, "The density of the time to ruin in the classical Poisson risk model", *ASTIN Bulletin* 35(1):45–60, 2005, <https://doi.org/10.2143/AST.35.1.583165>, Section 3, the display before (4) and equation (4).
