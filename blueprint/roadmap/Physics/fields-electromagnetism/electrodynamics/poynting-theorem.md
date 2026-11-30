# Poynting's theorem

The electromagnetic energy density $u = \tfrac{\epsilon_0}{2}|E|^2 + \tfrac{\epsilon_0 c^2}{2}|B|^2$ and the Poynting vector $S = \epsilon_0 c^2 E\times B$ satisfy the local balance $\partial_t u + \nabla\cdot S = -E\cdot j$: field energy is lost only by flow and by work done on charges.

Let $\Omega \subseteq \mathbb R^3$ and $J \subseteq \mathbb R$ be open, $c > 0$, $\epsilon_0 > 0$, let $E, B : \Omega \times J \to \mathbb R^3$ be continuously differentiable and $j : \Omega\times J \to \mathbb R^3$ continuous, and suppose

$$\nabla\times E = -\frac{\partial B}{\partial t}, \qquad c^2\,\nabla\times B = \frac{j}{\epsilon_0} + \frac{\partial E}{\partial t}.$$

Then, with

$$u = \frac{\epsilon_0}{2}\, E\cdot E + \frac{\epsilon_0 c^2}{2}\, B\cdot B, \qquad S = \epsilon_0 c^2\, E\times B,$$

the identity $\partial_t u + \nabla\cdot S = -E\cdot j$ holds at every point of $\Omega\times J$. Consequently, for every closed box $V \subset \Omega$,

$$\frac{d}{dt}\int_V u\, dV + \oint_{\partial V} S\cdot n\, dA = -\int_V E\cdot j\, dV .$$

The divergence equations are not used, and the density $u$ and flux $S$ are not unique: the source shows other choices satisfying the same balance.

## Depends on

None.

## Proof depends on

- [Divergence theorem for the six faces of a box](../../electromagnetism-and-circuits/fields-and-waves/charge-conservation-through-the-faces-of-a-box/sum-box-outward-flux-eq-integral-diverge.md)

## Expansion

Use the product rule $\nabla\cdot(B\times E) = E\cdot(\nabla\times B) - B\cdot(\nabla\times E)$, substitute both curl equations, and recognize $E\cdot\partial_t E = \tfrac12\partial_t |E|^2$ and $B\cdot\partial_t B = \tfrac12\partial_t |B|^2$. The integral form follows from the divergence theorem on the box and differentiation under the integral sign. With $\mu_0 = 1/(\epsilon_0 c^2)$, $S = E\times B/\mu_0$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 27-2 and Section 27-3, Eqs. (27.6)–(27.15), and Section 27-4; free online edition, California Institute of Technology, [Chapter 27](https://www.feynmanlectures.caltech.edu/II_27.html).
