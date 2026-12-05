# Conformal invariance of the planar Dirichlet inner product and Green's function

On a proper simply connected domain $D \subsetneq \mathbb{C}$, the Sobolev space $H_0^1(D)$ with Dirichlet inner product $(f, g)_\nabla = \frac{1}{2\pi}\int_D \nabla f \cdot \nabla g\,dx$ and the Dirichlet Green's function $G_D(x, y)$ are invariant under biholomorphisms.

Let $D \subsetneq \mathbb{C}$ be a planar Greenian domain (an open connected set whose complement has positive logarithmic capacity, in particular any bounded domain or proper simply connected domain). Define the **Dirichlet inner product** on smooth compactly supported functions $f, g \in C_c^\infty(D)$ by

$$
(f, g)_\nabla := \frac{1}{2\pi} \int_D \nabla f(x) \cdot \nabla g(x)\, dx,
$$

and let $H_0^1(D)$ denote the Hilbert-space completion of $C_c^\infty(D)$ under $\|\cdot\|_\nabla$. Let $G_D(x, y)$ be the Dirichlet Green's function for $-\frac{1}{2\pi}\Delta$ on $D$, satisfying $G_D(x, y) = -\log |x - y| + h_x(y)$ with $h_x$ harmonic on $D$ and vanishing on $\partial D$ (for the unit disk $\mathbb{D}$, $G_{\mathbb{D}}(x, y) = \log \left|\frac{1 - \bar{x} y}{x - y}\right|$). For any conformal bijection $\varphi : D \to D'$, the pullback $f \mapsto f \circ \varphi$ is a unitary isomorphism $H_0^1(D') \to H_0^1(D)$, and $G_{D'}(\varphi(x), \varphi(y)) = G_D(x, y)$.

## Depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](discrete-gaussian-free-field.md)

## Proof depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](discrete-gaussian-free-field.md)

## Sources

- S. Sheffield, *Gaussian free fields for mathematicians*, Probab. Theory Related Fields 139 (2007), 521–541, [Springer](https://doi.org/10.1007/s00440-006-0050-1), Section 2.1 and Section 4.1.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492), Chapter 1 (Dirichlet inner product and conformal invariance).
