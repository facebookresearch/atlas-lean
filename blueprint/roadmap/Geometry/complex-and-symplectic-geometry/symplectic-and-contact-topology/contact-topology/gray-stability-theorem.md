# Gray's stability theorem

On a closed manifold, any smooth one-parameter family of contact structures is induced by a smooth global isotopy, showing that contact structures have no nontrivial continuous deformations up to isotopy.

Let $M$ be a compact Hausdorff smooth manifold without boundary of odd dimension $2n + 1$ ($n \ge 1$), and let $\{\xi_t\}_{t \in [0, 1]}$ be a smooth $1$-parameter family of contact structures on $M$.

Then there exists a smooth isotopy $\psi : [0, 1] \times M \to M$ with $\psi_0 = \operatorname{id}_M$ such that

$$
d\psi_t(\xi_0) = \xi_t \qquad \text{for all } t \in [0, 1].
$$

Equivalently, if $\xi_t = \ker \alpha_t$ is defined by a smooth family of contact $1$-forms $\alpha_t$, there exist a smooth isotopy $\psi_t$ and a smooth positive function $\lambda : [0, 1] \times M \to (0, \infty)$ such that $\psi_t^*\alpha_t = \lambda_t \alpha_0$ for all $t \in [0, 1]$.

Unlike Moser's theorem for symplectic forms, no cohomology condition is needed on $\alpha_t$: requiring $X_t \in \xi_t$ yields the nondegenerate linear equation $\iota_{X_t} d\alpha_t|_{\xi_t} = -\dot\alpha_t|_{\xi_t}$ along $\xi_t$, with $\mu_t = \dot\alpha_t(R_{\alpha_t})$ determining $\lambda_t$. By contrast, contact *forms* are not stable: their Reeb dynamics can change continuously.

## Depends on

- [Contact manifolds, contact structures, and contactomorphisms](contact-manifold-and-contact-structure.md)
- [Existence, uniqueness, and invariance of the Reeb vector field](reeb-vector-field-existence-and-uniqueness.md)
- [Vector fields on compact manifolds are complete](../../../differential-topology/integral-curves-and-flows/maximal-mflow-domain-eq-univ-of-compact.md)

## Proof depends on

- [Existence, uniqueness, and invariance of the Reeb vector field](reeb-vector-field-existence-and-uniqueness.md)
- [Vector fields on compact manifolds are complete](../../../differential-topology/integral-curves-and-flows/maximal-mflow-domain-eq-univ-of-compact.md)

## Sources

- J. W. Gray, *Some global properties of contact structures*, Ann. of Math. 69 (1959), 421–450, Theorem 2.2, [doi:10.2307/1970192](https://doi.org/10.2307/1970192).
- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), Theorem 2.2.2 (Gray's stability theorem).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.5 (Gray stability).
