# Ultra-correlated families with COOP above COOP_c

Is the noisy-correlated reference value of the co-orientational order parameter an upper bound for it? This page considers two fiber families whose angles are paired in a globally ordered way instead of by random noise, and compares their co-orientational order parameter with that reference value.

**Setting.** Let $P = \{\vec p_i\}$ and $Q = \{\vec q_i\}$ be two families of planar unit pseudo-vectors at the same sites $i$, and let $\langle\cdot\rangle$ be the mean over sites. For $K \in \{P, Q\}$ with members $\vec k_i$, the orientational order parameter $\mathrm{OOP}_K$ is the largest eigenvalue of the order tensor $\mathbb T_K = 2\langle \vec k_i \vec k_i^{\mathsf T}\rangle - \mathbb I$. Let $\vec f_i = (p_{i,x} q_{i,x} + p_{i,y} q_{i,y},\ p_{i,x} q_{i,y} - p_{i,y} q_{i,x})$. The co-orientational order parameter $\mathrm{COOP}_{PQ}$ (written $\mathrm{COOP}$) is the largest eigenvalue of $\mathbb T_{PQ} = 2\langle \vec f_i \vec f_i^{\mathsf T}\rangle - \mathbb I$, as in [Orientational and co-orientational order parameters of planar fibers](orientational-and-co-orientational-order.md). The noisy-correlated reference value is $\mathrm{COOP}_c = \min(\mathrm{OOP}_P, \mathrm{OOP}_Q)/\max(\mathrm{OOP}_P, \mathrm{OOP}_Q)$, the smaller order parameter divided by the larger, as in [Noisy-correlated COOP is the ratio of the OOPs](noisy-correlated-coop-is-the-ratio-of-the-oops.md). The construction has $2n$ sites. A fiber at angle $\phi$ is $(\cos\phi, \sin\phi)$. For $i = 1, \dots, n$, the fibers $\vec p_i$ and $\vec p_{n+i}$ have angles $\alpha_i$ and $-\alpha_i$, and the fibers $\vec q_i$ and $\vec q_{n+i}$ have angles $\alpha_i + \theta_i$ and $-\alpha_i - \theta_i$. So each set of angles is paired in decreasing order. Take $\theta_i = \theta$ constant, with $\alpha_i > 0$ (so $P$ is not perfectly aligned), $\theta > 0$ (so $P$ and $Q$ are not identical) and $\alpha_i + \theta \le \pi/4$.

**Theorem.** For the families above, pairing angles in decreasing order ("ultra-correlated" families) gives $\mathrm{COOP} > \mathrm{COOP}_c$.

## Depends on

- [Orientational and co-orientational order parameters of planar fibers](orientational-and-co-orientational-order.md)
- [Noisy-correlated COOP is the ratio of the OOPs](noisy-correlated-coop-is-the-ratio-of-the-oops.md)

## Proof depends on

- [Orientational and co-orientational order parameters of planar fibers](orientational-and-co-orientational-order.md)
- [Noisy-correlated COOP is the ratio of the OOPs](noisy-correlated-coop-is-the-ratio-of-the-oops.md)

## Sources

- N. K. Drew, M. A. Eagleson, D. B. Baldo, K. K. Parker, A. Grosberg, "Metrics for assessing cytoskeletal orientational correlations and consistency", *PLoS Computational Biology* 11(4) (2015) e1004190. Theorem 7 (ultra-correlated COOP), Eqs. (31)–(37). <https://doi.org/10.1371/journal.pcbi.1004190>. PMCID: PMC4388480.
