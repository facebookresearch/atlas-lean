# Exact, graded, and Spin Lagrangian branes

An exact Lagrangian brane in a Liouville manifold combines an exact conical-at-infinity Lagrangian submanifold with a grading lift for $\mathbb Z$-graded Floer cohomology and a Spin (or relative Pin) structure fixing coherent orientations of polygon moduli spaces.

Let $(\widehat W, \widehat\lambda)$ be a $2n$-dimensional Liouville manifold ($n \ge 1$) with $2c_1(\widehat W, \widehat\omega) = 0$, equipped with a nowhere-vanishing quadratic complex volume form $\eta^2 \in \Gamma((\Lambda^n_{\mathbb C} T^*\widehat W)^{\otimes 2})$ (with respect to a compatible almost complex structure $J$), and a background cohomology class $b \in H^2(\widehat W; \mathbb Z/2)$.

1. **Admissible exact Lagrangian:** An embedded Lagrangian submanifold $L \subset (\widehat W, d\widehat\lambda)$ is **admissible exact** if it is either closed or properly embedded and **conical at infinity**—meaning $L \cap ([r_0, \infty) \times \partial W) = [r_0, \infty) \times \partial L$ for a closed Legendrian submanifold $\partial L \subset (\partial W, \alpha)$—and carries a chosen primitive $f_L \in C^\infty(L, \mathbb R)$ with $\widehat\lambda|_L = df_L$ that is locally constant on the conical end.

2. **Grading structure:** The squared phase map $\alpha_L : L \to S^1 = \mathbb R/\mathbb Z$ sends $x \in L$ to $\arg(\eta^2(v_1 \wedge \cdots \wedge v_n)) / (2\pi)$ for any basis $(v_1, \dots, v_n)$ of $T_x L$. Its homotopy class is the Maslov class $\mu_L \in H^1(L; \mathbb Z)$. When $\mu_L = 0$, a **grading** on $L$ is a smooth lift $\tilde\alpha_L : L \to \mathbb R$ satisfying $\tilde\alpha_L \bmod \mathbb Z = \alpha_L$ (equivalently $\exp(2\pi i \tilde\alpha_L) = \eta^2|_L / |\eta^2|_L|$ in $S^1 \subset \mathbb C$). Any transverse intersection point $x \in L_0 \cap L_1$ of graded Lagrangians receives a canonical Maslov degree $\deg(x) \in \mathbb Z$ satisfying $\deg_{L_0, L_1}(x) + \deg_{L_1, L_0}(x) = n$.

3. **Spin / relative Pin structure:** A **Spin structure** on an oriented Lagrangian $L$ (or, more generally, a **relative Pin structure** with respect to the background class $b$, requiring $w_2(TL) = b|_L$) determines coherent orientations on the determinant line bundles of all linearized Cauchy–Riemann operators on boundary-marked disks with boundary on $L$. A tuple $(L, f_L, \tilde\alpha_L, P_L)$ of exact Lagrangian, primitive, grading, and Spin (or relative Pin) structure is an **exact Lagrangian brane**.

## Depends on

- [Liouville domains and symplectic completion](liouville-domain-and-symplectic-completion.md)
- [Lagrangian submanifolds and graphs of symplectomorphisms](../linear-and-local-symplectic-geometry/lagrangian-submanifold.md)
- [Lagrangian Grassmannian and the Maslov index](../linear-and-local-symplectic-geometry/lagrangian-grassmannian-and-maslov-index.md)
- [Lagrangian and exact Lagrangian graphs of one-forms](../linear-and-local-symplectic-geometry/exact-lagrangian-graphs-in-cotangent-bundles.md)

## Proof depends on

- [Liouville domains and symplectic completion](liouville-domain-and-symplectic-completion.md)
- [Lagrangian submanifolds and graphs of symplectomorphisms](../linear-and-local-symplectic-geometry/lagrangian-submanifold.md)
- [Lagrangian Grassmannian and the Maslov index](../linear-and-local-symplectic-geometry/lagrangian-grassmannian-and-maslov-index.md)
- [Contractibility of compatible almost complex structures](../linear-and-local-symplectic-geometry/contractibility-of-compatible-almost-complex-structures.md)

## Sources

- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §11h–12a (Graded Lagrangians, Spin structures, and exact Lagrangian branes), [doi:10.4171/063](https://doi.org/10.4171/063).
- M. Abouzaid, *On the wrapped Fukaya category and based loops*, J. Symplectic Geom. 10 (2012), 27–79, §1 and Appendix A (Relative Pin structures and background classes), [doi:10.4310/jsg.2012.v10.n1.a3](https://doi.org/10.4310/jsg.2012.v10.n1.a3).
- D. Auroux, *A beginner's introduction to Fukaya categories*, Bolyai Soc. Math. Stud. 26, Springer, 2014, 85–136, §1.3, [doi:10.1007/978-3-319-02036-5_3](https://doi.org/10.1007/978-3-319-02036-5_3).
