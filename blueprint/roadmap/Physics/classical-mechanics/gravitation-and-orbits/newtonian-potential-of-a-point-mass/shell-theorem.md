# Newton's shell theorem

A thin uniform spherical shell of mass $M$ and radius $R>0$ has Newtonian potential $-GM/r$ at distance $r\ge R$ from its centre and the constant $-GM/R$ for $r\le R$: outside it attracts like a point mass at the centre, inside it exerts no force.

Let $\sigma_R$ be the uniform probability measure on the sphere $\{|\mathbf y| = R\}\subset\mathbb R^3$, $R>0$, and $M\ge0$, $G>0$. The shell potential is

$$\Phi(\mathbf x) = -GM\int \frac{d\sigma_R(\mathbf y)}{|\mathbf x-\mathbf y|},$$

finite for every $\mathbf x$ (the singularity on the sphere is integrable). Then $\Phi(\mathbf x) = -GM/|\mathbf x|$ for $|\mathbf x|\ge R$ and $\Phi(\mathbf x) = -GM/R$ for $|\mathbf x|\le R$; so $-\nabla\Phi(\mathbf x) = -GM\mathbf x/|\mathbf x|^3$, the field of [the point-mass potential](has-gradient-at-point-mass-potential.md), for $|\mathbf x|>R$, and $-\nabla\Phi = 0$ for $|\mathbf x|<R$. By superposition over radii, a ball whose density depends only on the radius acts outside it like a point mass at its centre.

## Depends on

- [Gradient of the point-mass potential](has-gradient-at-point-mass-potential.md)

## Proof depends on

- [Gradient of the point-mass potential](has-gradient-at-point-mass-potential.md)

## Expansion

With $r = |\mathbf x|$ and polar angle $\vartheta$ measured from $\mathbf x$, $\int d\sigma_R/|\mathbf x-\mathbf y| = \tfrac12\int_0^\pi \sin\vartheta\,(r^2+R^2-2rR\cos\vartheta)^{-1/2}\,d\vartheta = (r+R-|r-R|)/(2rR)$ for $r>0$, which is $1/r$ for $r\ge R$ and $1/R$ for $r\le R$. The endpoint $r = R$ is included: there $|\mathbf x - \mathbf y| = 2R\sin(\vartheta/2)$, the integrand $\sin\vartheta/(2R\sin(\vartheta/2)) = \cos(\vartheta/2)/R$ is bounded, and $\tfrac12\int_0^\pi \cos(\vartheta/2)\,d\vartheta/R = 1/R$. The case $r=0$ is immediate. The field outside then follows from the point-mass gradient.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 13-4: [Chapter 13](https://www.feynmanlectures.caltech.edu/I_13.html).
