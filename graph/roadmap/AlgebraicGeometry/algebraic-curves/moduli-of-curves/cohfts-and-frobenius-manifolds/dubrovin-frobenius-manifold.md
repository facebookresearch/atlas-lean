# Dubrovin Frobenius manifold

A Dubrovin Frobenius manifold is a complex (or formal) manifold $M$ equipped with a flat nondegenerate symmetric metric $\eta$, a commutative associative unital Frobenius algebra multiplication $\circ$ on each tangent space $T_p M$ arising locally from a WDVV prepotential $F$, a flat identity vector field $e$, and a quasi-homogeneous Euler vector field $E$.

Formally, a **Frobenius manifold** of conformal dimension (charge) $d \in \mathbb{C}$ is a tuple $(M, \eta, \circ, e, E)$ where $M$ is an $N$-dimensional complex manifold (or formal neighborhood of $0 \in \mathbb{C}^N$) equipped with:

1. a holomorphic nondegenerate symmetric bilinear pairing $\eta \colon TM \otimes TM \to \mathcal{O}_M$ whose Levi-Civita connection $\nabla$ is **flat** (so local flat coordinates $(t^1, \dots, t^N)$ exist with constant $\eta_{\alpha\beta} = \eta(\partial_\alpha, \partial_\beta)$);
2. a commutative associative $\mathcal{O}_M$-bilinear product $\circ \colon TM \otimes TM \to TM$ compatible with $\eta$ ($\eta(X \circ Y, Z) = \eta(X, Y \circ Z)$) such that the symmetric $3$-tensor $c(X, Y, Z) := \eta(X \circ Y, Z)$ has totally symmetric covariant derivative $(\nabla_W c)(X, Y, Z)$ — equivalently, in flat coordinates there exists locally a holomorphic **prepotential** $F(t)$ solving the WDVV equations with $c_{\alpha\beta\gamma} = \partial_\alpha \partial_\beta \partial_\gamma F$;
3. a **flat identity** vector field $e \in \Gamma(M, TM)$ satisfying $e \circ X = X$ and $\nabla e = 0$;
4. an **Euler vector field** $E \in \Gamma(M, TM)$ with $\nabla(\nabla E) = 0$ (linear in flat coordinates) satisfying the scaling laws

$$\mathcal{L}_E(\circ) = \circ, \qquad \mathcal{L}_E(\eta) = (2 - d)\,\eta, \qquad \mathcal{L}_E(e) = -e,$$

which in flat coordinates implies that the prepotential $F(t)$ is quasi-homogeneous of weight $3 - d$ up to quadratic terms: $E(F) = (3 - d) F + Q(t)$ with $\deg Q \le 2$.

Every Frobenius manifold also carries a second contravariant flat metric, the **intersection form** $g(\omega_1, \omega_2) := i_E(\omega_1 \circ \omega_2)$, on the open locus where $\det(g^{\alpha\beta}) \ne 0$; together $(g, \eta^{-1})$ forms a **flat pencil of metrics** inducing a compatible bihamiltonian pair of hydrodynamic-type Poisson brackets on the formal loop space $\mathcal{L} M$.

## Depends on

- [Frobenius algebras and WDVV associativity equations from CohFTs](wdvv-associativity-equations-from-cohfts.md)

## Proof depends on

- [Frobenius algebras and WDVV associativity equations from CohFTs](wdvv-associativity-equations-from-cohfts.md)

## Sources

- B. Dubrovin, *Geometry of 2D topological field theories*, in *Integrable Systems and Quantum Groups*, Lecture Notes in Mathematics 1620, Springer, 1996, Lecture 1, Definition 1.2, pp. 136–148, [https://doi.org/10.1007/BFb0094793](https://doi.org/10.1007/BFb0094793).
- Y. I. Manin, *Frobenius Manifolds, Quantum Cohomology, and Moduli Spaces*, AMS, 1999, Chapter I, §1–§3, pp. 17–47, [https://doi.org/10.1090/coll/047](https://doi.org/10.1090/coll/047).
- C. Hertling, *Frobenius Manifolds and Moduli Spaces for Singularities*, Cambridge Tracts in Mathematics 151, Cambridge University Press, 2002, Chapter 1, §1.1–§1.2, pp. 5–21, [https://doi.org/10.1017/CBO9780511543104](https://doi.org/10.1017/CBO9780511543104).
