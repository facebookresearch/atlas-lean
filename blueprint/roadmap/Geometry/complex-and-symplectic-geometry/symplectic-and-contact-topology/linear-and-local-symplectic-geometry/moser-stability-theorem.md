# Moser's stability theorem

On a closed manifold, any smooth one-parameter family of symplectic forms representing the same de Rham cohomology class is pulled back to the initial form by a smooth global isotopy.

Let $M$ be a compact Hausdorff smooth manifold without boundary of dimension $2n$ ($n \ge 1$), and let $\{\omega_t\}_{t \in [0, 1]}$ be a smooth family of symplectic forms on $M$ such that the de Rham cohomology class $[\omega_t] \in H^2_{\mathrm{dR}}(M; \mathbb R)$ is independent of $t$. Equivalently, there exists a smooth family of $1$-forms $\sigma_t \in \Omega^1(M)$ ($t \in [0, 1]$) satisfying

$$
\frac{d\omega_t}{dt} = d\sigma_t \qquad \text{for all } t \in [0, 1].
$$

Then there exists a smooth isotopy $\psi : [0, 1] \times M \to M$ such that $\psi_0 = \operatorname{id}_M$ and $\psi_t^*\omega_t = \omega_0$ for all $t \in [0, 1]$.

The compactness hypothesis ensures both that a smooth family of primitives $\sigma_t$ exists (via Hodge theory or a finite good cover) and that the unique time-dependent vector field $X_t$ determined by $\iota_{X_t}\omega_t = -\sigma_t$ integrates to a global isotopy on $[0, 1] \times M$.

## Depends on

- [Symplectic manifold and symplectomorphism](symplectic-manifold-and-symplectomorphism.md)
- [Symplectic vector fields and Cartan's magic formula](symplectic-vector-field-and-cartan-formula.md)
- [Vector fields on compact manifolds are complete](../../../differential-topology/integral-curves-and-flows/maximal-mflow-domain-eq-univ-of-compact.md)

## Proof depends on

- [Symplectic vector fields and Cartan's magic formula](symplectic-vector-field-and-cartan-formula.md)
- [Vector fields on compact manifolds are complete](../../../differential-topology/integral-curves-and-flows/maximal-mflow-domain-eq-univ-of-compact.md)

## Sources

- J. Moser, *On the volume elements on a manifold*, Trans. Amer. Math. Soc. 120 (1965), 286–294, §4, [doi:10.1090/S0002-9947-1965-0182927-5](https://doi.org/10.1090/S0002-9947-1965-0182927-5).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.2 (Moser's stability theorem).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), Theorem 7.2 (Moser's theorem).
