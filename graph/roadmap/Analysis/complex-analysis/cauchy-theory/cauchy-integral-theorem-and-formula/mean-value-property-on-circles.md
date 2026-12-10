# Mean value property of holomorphic functions

Let $w \in \mathbb{C}$ and $R > 0$, and let $f = u + iv$, with $u = \operatorname{Re} f$ and $v = \operatorname{Im} f$, be holomorphic (complex-differentiable at every point) on an open set containing the closed disc $\{z \in \mathbb{C} : |z - w| \le R\}$. Then the value of $f$ at the centre is the average of its values over the circle of radius $R$, and the same holds for its real and imaginary parts:

$$
f(w) = \frac{1}{2\pi} \int_0^{2\pi} f\bigl(w + R e^{it}\bigr)\,dt, \qquad
u(w) = \frac{1}{2\pi} \int_0^{2\pi} u\bigl(w + R e^{it}\bigr)\,dt, \qquad
v(w) = \frac{1}{2\pi} \int_0^{2\pi} v\bigl(w + R e^{it}\bigr)\,dt .
$$

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Cauchy's integral formula for a circle](cauchy-integral-formula-for-a-circle.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Corollary 4.4.2, §4.4, pp. 71–72.
