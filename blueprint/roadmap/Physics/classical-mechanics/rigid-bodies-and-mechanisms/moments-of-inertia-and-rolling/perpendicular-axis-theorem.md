# Perpendicular-axis theorem for a plane lamina

For a mass distribution lying in the plane $z=0$, the moment of inertia about the $z$-axis is the sum of the moments about the $x$- and $y$-axes: $I_z = I_x + I_y$.

Let $\mu$ be a finite positive Borel measure on $\mathbb R^3$ (the mass distribution) with $\int |\mathbf r|^2\,d\mu < \infty$, and define

$$I_x = \int (y^2+z^2)\,d\mu,\qquad I_y = \int (x^2+z^2)\,d\mu,\qquad I_z = \int (x^2+y^2)\,d\mu.$$

In general $I_x + I_y - I_z = 2\int z^2\,d\mu \ge 0$. Hence $I_z = I_x + I_y$ if and only if $\mu$ is concentrated on the plane $z = 0$ (that is, $\mu(\{z\ne0\})=0$). Example: for a uniform disc of mass $M$ and radius $R$ in the plane $z=0$, centered at the origin, $I_z=MR^2/2$. The $x$- and $y$-axes are diameters, so by rotational symmetry $I_x=I_y=MR^2/4$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Add the first two integrals and subtract the third; the identity is pointwise in the integrand. The integral $\int z^2\,d\mu$ vanishes iff $z = 0$ $\mu$-almost everywhere. The disc values follow from $I_z = \int_0^R r^2\,(2M r/R^2)\,dr$ and $I_x = I_y$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 19-3: [Chapter 19](https://www.feynmanlectures.caltech.edu/I_19.html).
- D. Tong, *Dynamics and Relativity*, [lecture notes](https://davidtong.org/pdfs/teaching/dynamics-and-relativity/dynrel.pdf), University of Cambridge, §5.4.2 ("A Disc"): the disc values $\tfrac12 Ma^2$ and $\tfrac14 Ma^2$ and the perpendicular axis theorem $I_z = I_x + I_y$ for a lamina.
