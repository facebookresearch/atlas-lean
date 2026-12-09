# Dubrovin–Zhang integrable hierarchy and polynomiality for semisimple Frobenius manifolds

Every calibrated semisimple Frobenius manifold $M$ determines a bihamiltonian dispersionless principal hierarchy whose quasi-Miura deformation via the Givental–Teleman CohFT free energies yields commuting dispersive flows and a polynomial first Poisson bracket.

Let $(M, \eta, \circ, e, E)$ be an $N$-dimensional calibrated semisimple Frobenius manifold with flat coordinates of Dubrovin's deformed connection $\widetilde{\nabla}$ near $z = 0$ generating Hamiltonian densities $\theta_{\alpha, p}(v)$ ($1 \le \alpha \le N$, $p \ge 0$).

1. **Dispersionless principal hierarchy and one-loop deformation (Dubrovin–Zhang 1998)**: the densities $\theta_{\alpha, p}$ define commuting hydrodynamic-type flows $\frac{\partial v^\beta}{\partial t^{\alpha, p}} = \eta^{\beta\gamma} \partial_x \frac{\partial \theta_{\alpha, p+1}}{\partial v^\gamma}$ on the formal loop space of $M$, bihamiltonian with respect to the flat pencil $(g, \eta^{-1})$, with an explicit genus-$1$ (one-loop) dispersive deformation;
2. **Polynomiality of the Dubrovin–Zhang hierarchy and first Poisson bracket (Buryak–Posthuma–Shadrin 2012)**: defining the higher-genus quasi-Miura transformation $v^\alpha \mapsto w^\alpha = v^\alpha + \eta^{\alpha\beta} \partial_x \partial_{t^{\beta, 0}} \sum_{g \ge 1} \hbar^{2g} \mathcal{F}_g$ from the Givental–Teleman descendant partition function of the associated semisimple CohFT produces commuting flows $\frac{\partial w^\alpha}{\partial t^{\beta, p}}$ and a deformed first Hamiltonian bracket whose coefficients are all differential polynomials in $(w, w_x, w_{xx}, \dots)$, specializing to the KdV hierarchy for $A_1$ ($N = 1$) and the $r$-KdV hierarchy for $A_{r-1}$;
3. **Double ramification hierarchy comparison (Buryak 2015)**: intersecting CohFT classes with double ramification cycles $\mathrm{DR}_g(A)$ constructs an intrinsically polynomial Hamiltonian integrable hierarchy directly from any CohFT without requiring semisimplicity.

## Depends on

- [Semisimple Frobenius manifolds, canonical coordinates, and Darboux–Egoroff equations](semisimple-frobenius-manifolds-and-canonical-coordinates.md)
- [Teleman's classification theorem for semisimple cohomological field theories](teleman-classification-of-semisimple-cohfts.md)
- [Gel'fand–Dikii polynomials and the formal KdV hierarchy](../witten-kontsevich-and-kdv/gelfand-dikii-polynomials-and-kdv-hierarchy.md)

## Proof depends on

- [Semisimple Frobenius manifolds, canonical coordinates, and Darboux–Egoroff equations](semisimple-frobenius-manifolds-and-canonical-coordinates.md)
- [Teleman's classification theorem for semisimple cohomological field theories](teleman-classification-of-semisimple-cohfts.md)
- [Ancestor and descendant potentials of a CohFT and Givental's quantization formula](ancestors-descendants-and-givental-quantization.md)
- [Gel'fand–Dikii polynomials and the formal KdV hierarchy](../witten-kontsevich-and-kdv/gelfand-dikii-polynomials-and-kdv-hierarchy.md)
- [The Witten–Kontsevich theorem](../witten-kontsevich-and-kdv/witten-kontsevich-theorem.md)

## Expansion

This frontier umbrella theorem is still to be expanded into modular steps:

- construction of the calibrated flat coordinates $\theta_{\alpha, p}$ of Dubrovin's connection, the bihamiltonian dispersionless principal hierarchy, and its one-loop deformation (Dubrovin–Zhang 1998, §1–§3);
- Givental-group action on evolutionary PDEs and proof that the deformed Dubrovin–Zhang flows and first Poisson bracket are differential polynomials in the jet variables (Buryak–Posthuma–Shadrin 2012, Theorem 1.1 and Theorem 1.2);
- construction of Buryak's double ramification (DR) hierarchy from $\mathrm{DR}_g(A)$ and comparison with the Dubrovin–Zhang hierarchy (Buryak 2015, §1–§4).

## Sources

- B. Dubrovin and Y. Zhang, *Bihamiltonian hierarchies in 2D topological field theory at one-loop approximation*, Comm. Math. Phys. 198 (1998), §1–§3, pp. 311–361, [https://doi.org/10.1007/s002200050480](https://doi.org/10.1007/s002200050480).
- A. Buryak, H. Posthuma, and S. Shadrin, *A polynomial bracket for the Dubrovin–Zhang hierarchies*, J. Differential Geom. 92 (2012), Theorem 1.1 and Theorem 1.2, pp. 153–185, [https://doi.org/10.4310/jdg/1352211225](https://doi.org/10.4310/jdg/1352211225).
- A. Buryak, *Double ramification cycles and integrable hierarchies*, Comm. Math. Phys. 336 (2015), §1–§4, pp. 1085–1107, [https://doi.org/10.1007/s00220-014-2235-2](https://doi.org/10.1007/s00220-014-2235-2).
