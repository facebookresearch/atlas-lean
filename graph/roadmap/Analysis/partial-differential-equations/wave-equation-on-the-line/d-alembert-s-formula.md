# D'Alembert's formula for the wave equation on the line

Let $f : \mathbb{R} \to \mathbb{R}$ be twice continuously differentiable and let $g : \mathbb{R} \to \mathbb{R}$ be continuously differentiable. Then the Cauchy problem

$$
u_{tt} = u_{xx}, \qquad u(0, \cdot) = f, \qquad u_t(0, \cdot) = g
$$

has exactly one classical solution $u : \mathbb{R}^2 \to \mathbb{R}$, namely

$$
u(t, x) = \frac{1}{2} \bigl[ f(x + t) + f(x - t) \bigr] + \frac{1}{2} \int_{-t}^{t} g(x + s)\, ds \qquad \text{for all } (t, x) \in \mathbb{R}^2,
$$

where for $t < 0$ the integral is oriented, $\int_{-t}^{t} = -\int_{t}^{-t}$.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](classical-solution-of-the-wave-equation-on-the-line.md)

## Sources

- B. K. Driver, *Analysis Tools with Applications*, lecture notes, University of California San Diego (file dated June 9, 2003), Theorem 37.9 and Eq. (37.13), §37.1, p. 792, with the problem (37.12) on p. 791, in the [author's copy of Parts XI and after](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf).
