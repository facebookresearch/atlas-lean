# Anti-correlated families with COOP below COOP_u

Is the uncorrelated reference value of the co-orientational order parameter a lower bound for it? This page considers two fiber families that are correlated in two different ways at different sites, and compares their co-orientational order parameter with that reference value.

**Setting.** Let $P = \{\vec p_i\}$ and $Q = \{\vec q_i\}$ be two families of planar unit pseudo-vectors at the same sites $i$, and let $\langle\cdot\rangle$ be the mean over sites. For $K \in \{P, Q\}$ with members $\vec k_i$, the orientational order parameter $\mathrm{OOP}_K$ is the largest eigenvalue of the order tensor $\mathbb T_K = 2\langle \vec k_i \vec k_i^{\mathsf T}\rangle - \mathbb I$. Let $\vec f_i = (p_{i,x} q_{i,x} + p_{i,y} q_{i,y},\ p_{i,x} q_{i,y} - p_{i,y} q_{i,x})$. The co-orientational order parameter $\mathrm{COOP}_{PQ}$ (written $\mathrm{COOP}$) is the largest eigenvalue of $\mathbb T_{PQ} = 2\langle \vec f_i \vec f_i^{\mathsf T}\rangle - \mathbb I$, as in [Orientational and co-orientational order parameters of planar fibers](orientational-and-co-orientational-order.md). The uncorrelated reference value is $\mathrm{COOP}_u = \mathrm{OOP}_P \cdot \mathrm{OOP}_Q$, as in [Uncorrelated COOP is the product of the OOPs](uncorrelated-coop-is-the-product-of-the-oops.md). The construction has two sites. Fix an angle $\alpha$ with $0 < \alpha < \pi/4$, and let $\vec p_1 = (\cos\alpha, \sin\alpha)$, $\vec p_2 = (\cos(-\alpha), \sin(-\alpha))$, $\vec q_1 = (\cos(\alpha + \pi/2), \sin(\alpha + \pi/2))$ and $\vec q_2 = (\cos(-\alpha), \sin(-\alpha))$. So the two families are perpendicular at the first site and parallel at the second.

**Theorem.** An explicit two-fiber construction ("anti-correlated" families correlated in two different ways) gives $\mathrm{COOP} < \mathrm{COOP}_u$: the families $P$ and $Q$ above satisfy $\mathrm{COOP}_{PQ} < \mathrm{OOP}_P \cdot \mathrm{OOP}_Q$.

## Depends on

- [Orientational and co-orientational order parameters of planar fibers](orientational-and-co-orientational-order.md)
- [Uncorrelated COOP is the product of the OOPs](uncorrelated-coop-is-the-product-of-the-oops.md)

## Proof depends on

- [Orientational and co-orientational order parameters of planar fibers](orientational-and-co-orientational-order.md)
- [Uncorrelated COOP is the product of the OOPs](uncorrelated-coop-is-the-product-of-the-oops.md)

## Sources

- N. K. Drew, M. A. Eagleson, D. B. Baldo, K. K. Parker, A. Grosberg, "Metrics for assessing cytoskeletal orientational correlations and consistency", *PLoS Computational Biology* 11(4) (2015) e1004190. Theorem 5 (anti-correlated COOP), Eqs. (23)–(27). <https://doi.org/10.1371/journal.pcbi.1004190>. PMCID: PMC4388480.
