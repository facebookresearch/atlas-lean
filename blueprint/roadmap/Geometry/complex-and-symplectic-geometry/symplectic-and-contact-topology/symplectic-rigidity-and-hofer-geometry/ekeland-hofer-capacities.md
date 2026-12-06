# Ekeland–Hofer capacities

The Ekeland–Hofer capacities form an increasing sequence of symplectic capacities on subsets of standard symplectic Euclidean space, extracted by $S^1$-equivariant minimax theory from the symplectic action functional on fractional Sobolev loop space.

Fix $n \ge 1$ and work on $(\mathbb R^{2n}, \omega_0)$ with $S^1 = \mathbb R / \mathbb Z$ acting by time-shift on the fractional Sobolev Hilbert space $E = H^{1/2}(S^1, \mathbb R^{2n})$. For a bounded open subset $U \subset \mathbb R^{2n}$ and a Hamiltonian $H$ in the family $\mathcal F(U)$ below, consider the symplectic action functional

$$
\Phi_H(x) = \frac{1}{2} \int_0^1 \langle -J_0 \dot x(t), x(t) \rangle\,dt - \int_0^1 H(x(t))\,dt, \qquad x \in E.
$$

(Here $\Phi_H$ follows Ekeland–Hofer's sign convention, whose critical points solve $\dot x = J_0 \nabla H$, opposite in sign to $\iota_{X_H}\omega_0 = dH$.) Using the Fadell–Rabinowitz cohomological $S^1$-index $\operatorname{ind}_{S^1}$ on the $S^1$-invariant sublevel sets of $\Phi_H$ (subject to admissible homeomorphism groups preserving the positive eigenspace $E^+$ of the action quadratic form), define for each integer $k \ge 1$ the $k$-th minimax critical value $c_k(H)$ and set

$$
c_k^{\mathrm{EH}}(U) = \inf\bigl\{c_k(H) : H \in \mathcal F(U)\bigr\} \in (0, \infty]
$$

over the family $\mathcal F(U)$ of smooth nonnegative Hamiltonians vanishing on a neighborhood of $\overline U$ and behaving like $a|z|^2$ at infinity with $a > \pi$ not an integer multiple of $\pi$. Then $0 < c_1^{\mathrm{EH}}(U) \le c_2^{\mathrm{EH}}(U) \le \cdots$, and each $c = c_k^{\mathrm{EH}}$ has Ekeland–Hofer's properties (M): $c(S) \le c(T)$ if $S \subseteq T$, $c(f(S)) = c(S)$ for every symplectic diffeomorphism $f$ of $\mathbb C^n$, and $c(\alpha S) = \alpha^2 c(S)$ (Ekeland–Hofer II, Definition 1, p. 553).

## Depends on

- [Hamiltonian vector fields and the symplectic Poisson bracket](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-vector-field-and-symplectic-poisson-bracket.md)
- [Symplectic capacity axioms](symplectic-capacity-axioms.md)

## Proof depends on

- [Hamiltonian vector fields and the symplectic Poisson bracket](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-vector-field-and-symplectic-poisson-bracket.md)
- [Symplectic capacity axioms](symplectic-capacity-axioms.md)

## Expansion

Expanding this node needs:

- The minimax definition of $c_k(H)$ in full: the Hamiltonian family $\mathcal F(U)$, the functional $\Phi_H$ on $E = H^{1/2}(S^1, \mathbb R^{2n})$, the Fadell–Rabinowitz $S^1$-index and the admissible deformations, and the minimax formula, each at its place in Ekeland–Hofer II, §2–3.
- The fractional Sobolev space $H^{1/2}(S^1, \mathbb R^{2n})$ and the Fadell–Rabinowitz $S^1$-index, which no page states yet.
- The extension of $c_k^{\mathrm{EH}}$ from bounded open sets to arbitrary subsets.

## Sources

- I. Ekeland and H. Hofer, *Symplectic topology and Hamiltonian dynamics II*, Math. Z. 203 (1990), 553–567, §2–3, [doi:10.1007/BF02570756](https://doi.org/10.1007/BF02570756).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §12.1 (Ekeland–Hofer capacities).
