# Legendrian submanifolds, Legendrian knots, and front/Lagrangian projections

A Legendrian submanifold of a $(2n+1)$-dimensional contact manifold is an $n$-dimensional submanifold everywhere tangent to the contact distribution; in $(\mathbb R^3, \xi_{\mathrm{std}})$, Legendrian knots are uniquely reconstructed from their front projections.

Let $(M, \xi)$ be a $(2n+1)$-dimensional contact manifold ($n \ge 1$).

1. A smooth submanifold $\Lambda \subset M$ is **isotropic** if $T_p\Lambda \subseteq \xi_p$ for every $p \in \Lambda$. Because $d\alpha_p|_{\xi_p}$ is symplectic on the $2n$-plane $\xi_p$, every isotropic submanifold satisfies $\dim \Lambda \le n$; an isotropic submanifold of maximal dimension $\dim \Lambda = n$ is called a **Legendrian submanifold**.

2. In dimension $3$, a **Legendrian knot** is a smooth embedding $L : S^1 \hookrightarrow (M^3, \xi)$ everywhere tangent to $\xi$, and two Legendrian knots are **Legendrian isotopic** if they are connected by a smooth $1$-parameter family of Legendrian embeddings.

3. In $(\mathbb R^3, \xi_{\mathrm{std}} = \ker(dz - y\,dx))$:
   - the **front projection** $\Pi_F(x, y, z) = (x, z)$ maps a generic Legendrian knot to an immersed closed curve with no vertical tangencies and only transverse double points and semicubical cusps; the missing coordinate is recovered everywhere by $y = dz/dx$, and at every crossing the strand of smaller slope passes in front (smaller $y$);
   - the **Lagrangian projection** $\Pi_L(x, y, z) = (x, y)$ maps $L$ to an exact immersed loop in $(\mathbb R^2, dx \wedge dy)$ enclosing zero signed area ($\oint y\,dx = 0$), with $z$ recovered up to an additive constant by integration.

## Depends on

- [Contact manifolds, contact structures, and contactomorphisms](contact-manifold-and-contact-structure.md)
- [Contact Darboux theorem](contact-darboux-theorem.md)

## Proof depends on

- [Contact manifolds, contact structures, and contactomorphisms](contact-manifold-and-contact-structure.md)
- [Contact Darboux theorem](contact-darboux-theorem.md)

## Sources

- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), §3.1–3.2 (Legendrian knots, front projections, and Lagrangian projections).
- J. B. Etnyre, *Legendrian and transversal knots*, in *Handbook of Knot Theory*, Elsevier, 2005, 105–185, [doi:10.1016/B978-044451452-3/50004-6](https://doi.org/10.1016/B978-044451452-3/50004-6).
