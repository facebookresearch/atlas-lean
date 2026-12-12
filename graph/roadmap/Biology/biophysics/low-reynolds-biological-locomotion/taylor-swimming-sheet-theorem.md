# Taylor's swimming sheet theorem

This node covers G. I. Taylor's foundational low-Reynolds-number propulsion theorem (1951) computing the swimming velocity of an infinite undulating flagellar sheet in a viscous Stokes fluid. Consider an infinite inextensible two-dimensional sheet immersed in a 2D incompressible Stokes fluid ($\nabla^4 \psi = 0$ for the stream function $\psi$) whose material points execute a small-amplitude traveling transverse wave $y(x, t) = b\,\sin(k x - \omega t)$ with dimensionless wave slope $\varepsilon = k b \ll 1$. Imposing no-slip boundary conditions on the moving sheet $y = b\sin(kx - \omega t)$ and vanishing stress at infinity, Taylor expanded the biharmonic stream function $\psi = \varepsilon \psi_1 + \varepsilon^2 \psi_2 + \cdots$ and proved that the sheet propels itself in the direction *opposite* to wave propagation at steady asymptotic swimming speed

$$
U = \frac{1}{2}\,\omega\, k\, b^2\,\left(1 + O\bigl((kb)^2\bigr)\right) = \frac{1}{2}\,c\,(kb)^2 + O\bigl((kb)^4\bigr),
$$

where $c = \omega / k$ is the phase speed of the wave (and also computed the exact leading-order rate of viscous energy dissipation).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Biharmonic stream-function formulation $\nabla^4 \psi = 0$ of 2D Stokes flow above and below the undulating boundary $y = b\sin(kx - \omega t)$ in the co-moving frame.
2. Exact $O(\varepsilon)$ first-order biharmonic solution $\psi_1$ satisfying linearized boundary conditions, showing zero net swimming at first order.
3. Exact $O(\varepsilon^2)$ domain-perturbation expansion yielding the steady far-field velocity $U = \frac{1}{2}\omega k b^2$ (Taylor, 1951) and exact power dissipation per unit wavelength.

## Sources

- G. I. Taylor, "Analysis of the swimming of microscopic organisms", *Proceedings of the Royal Society of London A* 209 (1951), 447–461.
- S. Childress, *Mechanics of Swimming and Flying*, Cambridge University Press, Cambridge, 1981.
