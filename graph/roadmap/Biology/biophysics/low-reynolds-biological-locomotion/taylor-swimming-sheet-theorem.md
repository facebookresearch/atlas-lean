# Taylor's swimming sheet propulsion formula

This node covers G. I. Taylor's (1951) second-order perturbation calculation of the swimming velocity of an infinite undulating sheet, a model of a flagellum, in a viscous Stokes fluid. Consider an infinite two-dimensional sheet immersed in a 2D incompressible Stokes fluid ($\nabla^4 \psi = 0$ for the stream function $\psi$) whose material points move purely transversely, so that the sheet is the small-amplitude traveling wave $y(x, t) = b\,\sin(k x - \omega t)$ with dimensionless wave slope $\varepsilon = k b \ll 1$. Imposing no-slip boundary conditions on the moving sheet $y = b\sin(kx - \omega t)$ and vanishing stress at infinity, Taylor expanded the biharmonic stream function as $\psi = \varepsilon \psi_1 + \varepsilon^2 \psi_2 + \cdots$ and found, at second order in $\varepsilon$, that the sheet propels itself in the direction *opposite* to wave propagation at steady swimming speed

$$
U = \frac{1}{2}\,\omega\, k\, b^2 = \frac{1}{2}\,c\,(kb)^2 \qquad \bigl(\text{to order } \varepsilon^2\bigr),
$$

where $c = \omega / k$ is the phase speed of the wave (he also computed the leading-order rate of viscous energy dissipation). An inextensible sheet with the same transverse wave must also move its material points longitudinally, at order $k b^2$, to preserve arc length; its swimming speed is again $U = \frac{1}{2}\omega k b^2$ to second order in $\varepsilon$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Biharmonic stream-function formulation $\nabla^4 \psi = 0$ of 2D Stokes flow above and below the undulating boundary $y = b\sin(kx - \omega t)$ in the co-moving frame.
2. Exact $O(\varepsilon)$ first-order biharmonic solution $\psi_1$ satisfying linearized boundary conditions, showing zero net swimming at first order.
3. Exact $O(\varepsilon^2)$ domain-perturbation expansion yielding the steady far-field velocity $U = \frac{1}{2}\omega k b^2$ (Taylor, 1951) and exact power dissipation per unit wavelength.

## Sources

- G. I. Taylor, "Analysis of the swimming of microscopic organisms", *Proceedings of the Royal Society of London A* 209 (1951), 447–461.
- S. Childress, *Mechanics of Swimming and Flying*, Cambridge University Press, Cambridge, 1981.
