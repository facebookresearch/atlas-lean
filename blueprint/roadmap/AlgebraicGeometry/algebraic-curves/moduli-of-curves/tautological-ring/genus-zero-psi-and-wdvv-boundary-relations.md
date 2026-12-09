# Boundary expression for $\psi_i$ and WDVV relations on $\overline{\mathcal{M}}_{0,n}$

On $\overline{\mathcal{M}}_{0,n}$ ($n \ge 3$), each cotangent line class $\psi_i$ is an explicit sum of separating boundary divisors, and pulling back the linear equivalence of points on $\overline{\mathcal{M}}_{0,4} \cong \mathbb{P}^1$ yields the WDVV divisor relations.

Let $n \ge 3$ and let $i, j, k \in \{1, \dots, n\}$ be any three distinct markings. Then in $A^1(\overline{\mathcal{M}}_{0,n}, \mathbb{Q})$:

1. $\psi_i$ equals the sum of all boundary divisors separating $i$ from $\{j, k\}$:

$$\psi_i = \sum_{\substack{S \subset \{1, \dots, n\} \\ i \in S,\; j, k \notin S}} [D_{0,S}];$$

2. for $n \ge 4$ and any four distinct markings $i, j, k, l$, pulling back the equality $[D(ij|kl)] = [D(ik|jl)] = [D(il|jk)]$ on $\overline{\mathcal{M}}_{0,4} \cong \mathbb{P}^1$ along the forgetful map $\overline{\mathcal{M}}_{0,n} \to \overline{\mathcal{M}}_{0,4}$ gives the WDVV relation

$$\sum_{\substack{i, j \in S \\ k, l \notin S}} [D_{0,S}] = \sum_{\substack{i, k \in S \\ j, l \notin S}} [D_{0,S}] = \sum_{\substack{i, l \in S \\ j, k \notin S}} [D_{0,S}].$$

In particular, on $\overline{\mathcal{M}}_{0,4} \cong \mathbb{P}^1$, $\psi_1 = [D(12|34)]$ has degree $1$, and the topological recursion relation in genus $0$ holds for every $n \ge 3$.

## Depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Keel's iterative blowup construction and Chow ring of $\overline{\mathcal{M}}_{0,n}$](../stable-curves-and-deligne-mumford/keel-blowup-construction-of-mbar-0-n.md)

## Proof depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Comparison of $\psi$-classes under the forgetful morphism](psi-class-pullback-comparison-lemma.md)
- [Keel's iterative blowup construction and Chow ring of $\overline{\mathcal{M}}_{0,n}$](../stable-curves-and-deligne-mumford/keel-blowup-construction-of-mbar-0-n.md)

## Sources

- S. Keel, *Intersection theory of moduli space of stable $N$-pointed curves of genus zero*, Trans. Amer. Math. Soc. 330 (1992), §1, pp. 546–550, [https://doi.org/10.2307/2153922](https://doi.org/10.2307/2153922).
- M. Kontsevich and Y. Manin, *Gromov–Witten classes, quantum cohomology, and enumerative geometry*, Comm. Math. Phys. 164 (1994), §2–§3, pp. 534–545, [https://doi.org/10.1007/BF02101490](https://doi.org/10.1007/BF02101490).
- D. Zvonkine, *An introduction to moduli spaces of curves and their intersection theory*, in *Handbook of Teichmüller Theory, Volume III*, EMS, 2012, §2.2, pp. 684–687, [https://doi.org/10.4171/103-1/12](https://doi.org/10.4171/103-1/12).
