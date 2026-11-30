# Potential of a polarized box equals that of its polarization charges

Outside a polarized box, the potential of its dipole density $P$ equals the potential of a volume charge $-\nabla\cdot P$ inside it and a surface charge $P\cdot n$ on its boundary.

Let $V = [a_1, b_1] \times [a_2, b_2] \times [a_3, b_3] \subset \mathbb R^3$ be a closed box, $P : \mathbb R^3 \to \mathbb R^3$ continuously differentiable on a neighbourhood of $V$, and $\epsilon_0 > 0$. For every $x \notin V$, the potential of the dipole density $P$ on $V$,

$$\phi(x) = \frac{1}{4\pi\epsilon_0} \int_V \frac{P(y) \cdot (x - y)}{|x - y|^3}\, dy,$$

equals the potential of the polarization charges:

$$\phi(x) = \frac{1}{4\pi\epsilon_0} \Big( \int_V \frac{\rho_{\mathrm{pol}}(y)}{|x - y|}\, dy + \oint_{\partial V} \frac{\sigma_{\mathrm{pol}}(y)}{|x - y|}\, dA_y \Big), \qquad \rho_{\mathrm{pol}} = -\nabla\cdot P, \quad \sigma_{\mathrm{pol}} = P \cdot n,$$

with $n$ the outward unit normal on the faces of $V$. The total polarization charge $\int_V \rho_{\mathrm{pol}} + \oint_{\partial V} \sigma_{\mathrm{pol}}$ is zero.

## Depends on

None.

## Proof depends on

- [Divergence theorem for the six faces of a box](../../electromagnetism-and-circuits/fields-and-waves/charge-conservation-through-the-faces-of-a-box/sum-box-outward-flux-eq-integral-diverge.md)

## Expansion

For fixed $x \notin V$ the map $y \mapsto 1/|x - y|$ is smooth near $V$ and $\nabla_y (1/|x - y|) = (x - y)/|x - y|^3$. Apply the divergence theorem on the box to $J(y) = P(y)/|x - y|$, whose divergence is $(\nabla\cdot P)/|x - y| + P \cdot (x - y)/|x - y|^3$. For the total charge apply it to $J = P$. The source uses these charges to rewrite Gauss's law in a dielectric as $\nabla\cdot(\epsilon_0 E + P) = \rho_{\mathrm{free}}$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 10-3, Eqs. (10.12) and (10.16), and Section 10-4; free online edition, California Institute of Technology, [Chapter 10](https://www.feynmanlectures.caltech.edu/II_10.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 36-1, Eqs. (36.1)–(36.2); free online edition, California Institute of Technology, [Chapter 36](https://www.feynmanlectures.caltech.edu/II_36.html).
