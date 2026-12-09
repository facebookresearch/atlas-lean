# Dubrovin's deformed flat connection on $TM \times \mathbb{C}^*$

On a Frobenius manifold $(M, \eta, \circ, e, E)$ of charge $d$, Dubrovin's $1$-parameter family of connections $\nabla^z_X Y = \nabla_X Y + z\, X \circ Y$ extends to a meromorphic flat connection on $TM \times \mathbb{C}^*$, and its flatness is equivalent to associativity, potentiality, and Euler quasi-homogeneity.

Define the endomorphisms $\mathcal{U}(X) := E \circ X$ (multiplication by the Euler vector field) and $\mu(X) := \frac{2 - d}{2} X - \nabla_X E$ (the Hodge grading operator, skew-symmetric with respect to $\eta$: $\eta(\mu X, Y) + \eta(X, \mu Y) = 0$) on $TM$. Pull back $TM$ to $M \times \mathbb{C}^*$ with coordinate $z \in \mathbb{C}^*$, and define **Dubrovin's extended deformed connection** $\widetilde{\nabla}$ by

$$\widetilde{\nabla}_X Y := \nabla_X Y + z \, X \circ Y, \qquad \widetilde{\nabla}_{\partial_z} Y := \partial_z Y + \mathcal{U}(Y) - \frac{1}{z} \mu(Y)$$

for tangent vector fields $X, Y$ along $M$ (and $\widetilde{\nabla}_X \partial_z = \widetilde{\nabla}_{\partial_z} \partial_z = 0$).

**Theorem (Dubrovin 1996).** Given a flat metric $(M, \eta, \nabla)$, a commutative $\eta$-symmetric product $\circ$ with flat unit $e$, and a linear vector field $E$ ($\nabla^2 E = 0$), the following are equivalent:

1. $(M, \eta, \circ, e, E)$ is a Frobenius manifold of charge $d$;
2. the extended deformed connection $\widetilde{\nabla}$ on $M \times \mathbb{C}^*$ is flat (zero curvature for all $z \in \mathbb{C}^*$).

In particular, along the $z$-direction the system $\widetilde{\nabla}_{\partial_z} \xi = 0$ is a meromorphic linear ODE on $\mathbb{P}^1_z$ with a regular singularity at $z = 0$ (exponents determined by $\mu$) and an irregular singularity of Poincaré rank $1$ at $z = \infty$ (controlled by $\mathcal{U} = E \circ -$).

## Depends on

- [Dubrovin Frobenius manifold](dubrovin-frobenius-manifold.md)

## Proof depends on

- [Dubrovin Frobenius manifold](dubrovin-frobenius-manifold.md)

## Sources

- B. Dubrovin, *Geometry of 2D topological field theories*, Lecture Notes in Mathematics 1620, Springer, 1996, Lecture 2, Proposition 2.1, pp. 166–176, [https://doi.org/10.1007/BFb0094793](https://doi.org/10.1007/BFb0094793).
- B. Dubrovin, *Painlevé transcendents in two-dimensional topological field theory*, in *The Painlevé Property*, CRM Series in Mathematical Physics, Springer, 1999, §2, pp. 296–307, [https://doi.org/10.1007/978-1-4612-1532-5_6](https://doi.org/10.1007/978-1-4612-1532-5_6).
