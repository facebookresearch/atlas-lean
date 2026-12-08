# Genus-zero Gromov–Witten invariants and quantum cohomology

On a closed semipositive symplectic manifold, the evaluation maps from moduli spaces of simple genus-zero $J$-holomorphic curves define deformation-invariant Gromov–Witten counts whose three-point numbers determine an associative quantum cohomology ring.

A closed $2n$-dimensional symplectic manifold $(M, \omega)$ is **semipositive** if every spherical homology class $A \in \pi_2(M)$ with $\langle [\omega], A \rangle > 0$ and $\langle c_1(M, \omega), A \rangle \ge 3 - n$ satisfies $\langle c_1(M, \omega), A \rangle \ge 0$ (automatic for $2n \le 6$, monotone manifolds, and Calabi–Yau manifolds).

1. **Genus-zero Gromov–Witten invariants:** For $J \in \mathcal J_{\mathrm{reg}}(M, \omega)$, $A \in H_2(M; \mathbb Z)$ with $A \neq 0$, and $m \ge 0$, the evaluation map $\operatorname{ev} : \mathcal M_{0, m}^*(A; J) \to M^m$ is a **pseudocycle** (its boundary has codimension at least $2$ by semipositivity and Gromov compactness) whose bordism class is independent of $J$ and of symplectic deformations of $\omega$. Pairing with cohomology classes $\alpha_1, \dots, \alpha_m \in H^*(M; \mathbb Z)$ defines multilinear invariants $\operatorname{GW}_{0,m,A}^M(\alpha_1,\dots,\alpha_m) \in \mathbb Z$ (vanishing unless $\sum_i \deg(\alpha_i) = 2n + 2c_1(A) + 2m - 6$). For $A = 0$ and $m = 3$, set $\operatorname{GW}_{0,3,0}^M(\alpha, \beta, \gamma) = \int_M \alpha \smile \beta \smile \gamma$, so that $(\alpha * \beta)_0 = \alpha \smile \beta$.

2. **Small quantum cohomology and WDVV associativity:** Over a Novikov ring $\Lambda$, the **quantum cup product**

    $$
    \alpha * \beta = \sum_{A \in H_2(M; \mathbb Z)} (\alpha * \beta)_A\,q^A, \qquad \int_M (\alpha * \beta)_A \smile \gamma = \operatorname{GW}_{0, 3, A}^M(\alpha, \beta, \gamma),
    $$

    is graded-commutative, has unit $1 \in H^0(M)$, and is **associative** (equivalently, the genus-$0$ Gromov–Witten potential satisfies the Witten–Dijkgraaf–Verlinde–Verlinde equations, proved by the splitting axiom on $\overline{\mathcal M}_{0, 4} \cong \mathbb C P^1$).

## Depends on

- [Gromov compactness theorem](gromov-compactness-theorem.md)
- [Transversality and regular moduli spaces of simple $J$-holomorphic curves](transversality-and-regular-moduli-spaces-of-simple-j-holomorphic-curves.md)

## Proof depends on

- [Gromov compactness theorem](gromov-compactness-theorem.md)
- [Transversality and regular moduli spaces of simple $J$-holomorphic curves](transversality-and-regular-moduli-spaces-of-simple-j-holomorphic-curves.md)

## Expansion

An expansion into modular lemmas separates:

- **Pseudocycles and intersection numbers:** definition of $k$-dimensional pseudocycles in $M^m$, bordism equivalence, and invariance of intersection pairings with transverse cycles (McDuff–Salamon, §6.5);
- **Codimension-two boundary bound under semipositivity:** verifying that all multiply covered and nodal bubble strata in $\overline{\mathcal M}_{0, m}(A; J)$ map into sets of codimension $\ge 2$ in $M^m$ (McDuff–Salamon, Theorem 6.6.1);
- **Gluing of nodal spheres:** constructing local gluing maps near simple nodal curves to establish the splitting axiom across the boundary strata of $\overline{\mathcal M}_{0, 4} \cong \mathbb C P^1$ (McDuff–Salamon, Chapter 10);
- **Associativity of $QH^*(M)$ (WDVV):** deducing $(\alpha * \beta) * \gamma = \alpha * (\beta * \gamma)$ from the equivalence of the two boundary splittings $(12|34)$ and $(14|23)$ in $\overline{\mathcal M}_{0, 4}$ (McDuff–Salamon, Theorem 11.1.14).

## Sources

- Y. Ruan and G. Tian, *A mathematical theory of quantum cohomology*, J. Differential Geom. 42 (1995), 259–367, [doi:10.4310/jdg/1214457234](https://doi.org/10.4310/jdg/1214457234).
- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), Chapter 7 (Gromov–Witten invariants for semipositive manifolds, Theorem 7.1.1) and Chapter 11 (Quantum cohomology, Theorem 11.1.14).
