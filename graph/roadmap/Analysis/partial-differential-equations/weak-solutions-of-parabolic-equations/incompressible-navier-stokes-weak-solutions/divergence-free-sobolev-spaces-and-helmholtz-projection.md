# Divergence-free Sobolev spaces H and V and the Helmholtz–Leray projection

The function spaces $H$ and $V$ enforce weak incompressibility and no-slip boundary conditions for viscous fluid velocity fields, and the Helmholtz–Leray projection orthogonally splits $L^2(U)^n$ into divergence-free fields and gradients.

Let $U \subseteq \mathbb{R}^n$ ($n \in \{2, 3\}$) be a bounded open Lipschitz domain, and define the smooth divergence-free test space

$$
\mathcal{V} = \bigl\{ \varphi \in C_c^\infty(U; \mathbb{R}^n) : \operatorname{div} \varphi = 0 \text{ in } U \bigr\}.
$$

Define the Hilbert spaces

$$
H = \overline{\mathcal{V}}^{\,L^2(U; \mathbb{R}^n)}, \qquad V = \overline{\mathcal{V}}^{\,H^1_0(U; \mathbb{R}^n)},
$$

endowed with the $L^2$ inner product $(u, v)_H = \int_U u \cdot v\,dx$ and the gradient inner product $((u, v))_V = \int_U \nabla u : \nabla v\,dx$. The Helmholtz–Leray projection is the $L^2$-orthogonal projection $\mathbb{P} : L^2(U; \mathbb{R}^n) \to H$. On a bounded Lipschitz domain, Temam's characterization identifies $H = \{u \in L^2(U; \mathbb{R}^n) : \operatorname{div} u = 0,\; u \cdot \nu|_{\partial U} = 0 \text{ in } H^{-1/2}(\partial U)\}$, $V = \{u \in H^1_0(U; \mathbb{R}^n) : \operatorname{div} u = 0\}$, and $H^\perp = \{\nabla q : q \in H^1(U)\}$.

## Depends on

- [Sobolev space $H^1_0(U)$](../../weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Weak divergence on a set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-divergence-on.md)
- [Bounded Lipschitz domain](../../regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [A complete subspace has an orthogonal projection](../../../hilbert-spaces/orthogonality-and-projections/orthogonal-projections/of-complete-space.md)

## Proof depends on

- [A complete subspace has an orthogonal projection](../../../hilbert-spaces/orthogonality-and-projections/orthogonal-projections/of-complete-space.md)
- [Weak divergence on a set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-divergence-on.md)
- [Bounded Lipschitz domain](../../regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)

## Sources

- [R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001](https://doi.org/10.1090/chel/343), Chapter I, Section 1.4, Theorems 1.4, 1.5, and 1.6, pp. 15–19.
