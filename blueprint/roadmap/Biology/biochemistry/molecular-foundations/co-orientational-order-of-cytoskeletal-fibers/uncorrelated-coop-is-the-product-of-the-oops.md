# Uncorrelated COOP is the product of the OOPs

What value does the co-orientational order parameter take when two families of planar fibers at the same sites have independent orientations? This page answers that question in terms of the orientational order parameters of the two families.

**Setting.** Let $P = \{\vec p_i\}$ and $Q = \{\vec q_i\}$ be two families of planar unit pseudo-vectors at the same sites $i$. Their components are $\vec p_i = (p_{i,x}, p_{i,y})$ and $\vec q_i = (q_{i,x}, q_{i,y})$, and $\langle\cdot\rangle$ is the mean over sites. For $K \in \{P, Q\}$ with members $\vec k_i$, the orientational order parameter $\mathrm{OOP}_K$ is the largest eigenvalue of the order tensor $\mathbb T_K = 2\langle \vec k_i \vec k_i^{\mathsf T}\rangle - \mathbb I$, and the director $\hat n_K$ is its eigenvector. Let $\vec f_i = (p_{i,x} q_{i,x} + p_{i,y} q_{i,y},\ p_{i,x} q_{i,y} - p_{i,y} q_{i,x}) = (\cos\theta_i, \sin\theta_i)$, where $\theta_i$ is the angle between $\vec p_i$ and $\vec q_i$. The co-orientational order parameter $\mathrm{COOP}_{PQ}$ is the largest eigenvalue of $\mathbb T_{PQ} = 2\langle \vec f_i \vec f_i^{\mathsf T}\rangle - \mathbb I$, as in [Orientational and co-orientational order parameters of planar fibers](orientational-and-co-orientational-order.md). By rotation invariance take both directors along $(1, 0)$, so with $\vec k_i = (\cos\varphi^K_i, \sin\varphi^K_i)$ we have $\mathrm{OOP}_K = \langle \cos 2\varphi^K_i\rangle$ and $\langle \sin 2\varphi^K_i\rangle = 0$. Write $\mathrm{COOP}_u$ for the co-orientational order parameter of such families when their orientations are independent.

**Theorem.** If the orientations of $P$ and $Q$ are independent, then

$$\mathrm{COOP}_u = \big\langle 2(p_{i,x} q_{i,x} + p_{i,y} q_{i,y})^2 - 1 \big\rangle = \langle 2p_{i,x}^2 - 1\rangle\,\langle 2 q_{i,x}^2 - 1\rangle = \mathrm{OOP}_P \cdot \mathrm{OOP}_Q .$$

## Depends on

- [Orientational and co-orientational order parameters of planar fibers](orientational-and-co-orientational-order.md)

## Proof depends on

- [Orientational and co-orientational order parameters of planar fibers](orientational-and-co-orientational-order.md)

## Expansion

*Uncorrelated.* With $\varphi^P_i, \varphi^Q_i$ the fiber angles, $2(\vec p_i \cdot \vec q_i)^2 - 1 = \cos 2(\varphi^P_i - \varphi^Q_i) = \cos 2\varphi^P_i \cos 2\varphi^Q_i + \sin 2\varphi^P_i \sin 2\varphi^Q_i$. Under independence the expectation factors, the sine terms vanish because both directors lie along $(1,0)$, and what remains is $\mathrm{OOP}_P\, \mathrm{OOP}_Q$. The same factorization kills the off-diagonal entry $\langle \sin 2\theta_i\rangle$ of $\mathbb T_{PQ}$, so this diagonal entry is its largest eigenvalue.

## Sources

- N. K. Drew, M. A. Eagleson, D. B. Baldo, K. K. Parker, A. Grosberg, "Metrics for assessing cytoskeletal orientational correlations and consistency", *PLoS Computational Biology* 11(4) (2015) e1004190. Theorem 4 (uncorrelated COOP limit), Eqs. (20)–(22). <https://doi.org/10.1371/journal.pcbi.1004190>. PMCID: PMC4388480.
