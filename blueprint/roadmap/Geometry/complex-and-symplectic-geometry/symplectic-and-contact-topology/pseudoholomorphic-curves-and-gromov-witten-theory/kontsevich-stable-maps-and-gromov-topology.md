# Kontsevich stable maps and Gromov convergence

A Kontsevich stable $J$-holomorphic map pairs a nodal marked Riemann surface with a $J$-holomorphic map whose constant components have finite automorphism groups, providing the limit objects for Gromov convergence.

Let $(M, \omega)$ be a symplectic manifold with smooth $\omega$-tame almost complex structure $J$, and fix integers $g \ge 0$, $m \ge 0$, and a homology class $A \in H_2(M; \mathbb Z)$.

1. A **nodal $m$-marked Riemann surface** $(\Sigma, j, \mathbf z, \nu)$ of arithmetic genus $g$ consists of a finite disjoint union $\Sigma = \bigsqcup_{\alpha \in T} \Sigma_\alpha$ of closed connected Riemann surfaces of genera $g_\alpha$, distinct ordered marked points $\mathbf z = (z_1, \dots, z_m)$ in the smooth locus, and a finite set of unordered nodal pairs $\{w^+_e, w^-_e\}$ (disjoint from $\mathbf z$) whose dual graph is connected with first Betti number $b_1$ satisfying $g = b_1 + \sum_{\alpha} g_\alpha$.

2. A tuple $(\Sigma, j, \mathbf z, \nu, u)$ where $u : \Sigma \to M$ is continuous across nodes ($u(w^+_e) = u(w^-_e)$), smooth and $J$-holomorphic on each component $\Sigma_\alpha$, and represents $\sum_\alpha (u_\alpha)_*[\Sigma_\alpha] = A$ is a **Kontsevich stable map** if its automorphism group is finite: equivalently, every component $\Sigma_\alpha$ on which $u_\alpha$ is constant satisfies $2g_\alpha - 2 + n_\alpha > 0$, where $n_\alpha$ is the number of special points (marked points plus half-nodes) on $\Sigma_\alpha$.

3. A sequence of smooth (or stable) $J_k$-holomorphic marked maps **Gromov-converges** to a stable $J$-holomorphic map $(\Sigma, j, \mathbf z, \nu, u)$ if, after domain reparametrizations and pinching vanishing neck curves onto the nodes, the maps converge in $C^\infty_{\mathrm{loc}}$ away from the nodes, the marked points converge, and the total energy converges without loss on the necks: $\lim_{k\to\infty} E(u_k) = \sum_\alpha E(u_\alpha)$.

## Depends on

- [Nonlinear Cauchy–Riemann operator and $J$-holomorphic curves](nonlinear-cauchy-riemann-operator-and-j-holomorphic-curves.md)
- [Energy–area identity for $J$-holomorphic curves](energy-identity-for-j-holomorphic-curves.md)

## Proof depends on

- [Nonlinear Cauchy–Riemann operator and $J$-holomorphic curves](nonlinear-cauchy-riemann-operator-and-j-holomorphic-curves.md)
- [Energy–area identity for $J$-holomorphic curves](energy-identity-for-j-holomorphic-curves.md)

## Expansion

Expanding this node needs:

- The precise conditions of Gromov convergence in item 3: the reparametrizations between components and the degenerating domains, in genus zero as in McDuff–Salamon, *J-holomorphic Curves and Symplectic Topology*, §5.2.
- A source that defines Gromov convergence of stable maps in every genus.

## Sources

- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), Chapter 5, §5.1–5.2 (Stable maps and Gromov convergence).
- M. Kontsevich, *Enumeration of rational curves via torus actions*, in *The Moduli Space of Curves*, Progr. Math. 129, Birkhäuser, 1995, 335–368, [doi:10.1007/978-1-4612-4264-2_12](https://doi.org/10.1007/978-1-4612-4264-2_12).
