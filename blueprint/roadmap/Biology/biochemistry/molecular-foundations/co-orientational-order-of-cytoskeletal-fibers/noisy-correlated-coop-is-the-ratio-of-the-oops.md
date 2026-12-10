# Noisy-correlated COOP is the ratio of the OOPs

When one family of planar fibers is a noisy copy of another, with each fiber rotated by its own random angle, what is the co-orientational order parameter of the two families? This page expresses it through the orientational order parameters of the two families.

**Setting.** Let $P = \{\vec p_i\}$ and $Q = \{\vec q_i\}$ be two families of planar unit pseudo-vectors at the same sites $i$, and let $\langle\cdot\rangle$ be the mean over sites. For $K \in \{P, Q\}$ with members $\vec k_i$, the orientational order parameter $\mathrm{OOP}_K$ is the largest eigenvalue of the order tensor $\mathbb T_K = 2\langle \vec k_i \vec k_i^{\mathsf T}\rangle - \mathbb I$, and the director $\hat n_K$ is its eigenvector. Let $\vec f_i = (p_{i,x} q_{i,x} + p_{i,y} q_{i,y},\ p_{i,x} q_{i,y} - p_{i,y} q_{i,x}) = (\cos\theta_i, \sin\theta_i)$, where $\theta_i$ is the angle between $\vec p_i$ and $\vec q_i$. The co-orientational order parameter $\mathrm{COOP}_{PQ}$ (written $\mathrm{COOP}$) is the largest eigenvalue of $\mathbb T_{PQ} = 2\langle \vec f_i \vec f_i^{\mathsf T}\rangle - \mathbb I$, as in [Orientational and co-orientational order parameters of planar fibers](orientational-and-co-orientational-order.md). By rotation invariance take both directors along $(1, 0)$, so with $\vec k_i = (\cos\varphi^K_i, \sin\varphi^K_i)$ we have $\mathrm{OOP}_K = \langle \cos 2\varphi^K_i\rangle$ and $\langle \sin 2\varphi^K_i\rangle = 0$. A noise rotation means $\varphi^Q_i = \varphi^P_i - \theta_i$, where the noise angle $\theta_i$ is independent of $\varphi^P_i$. Write $\mathrm{COOP}_c$ for the co-orientational order parameter of such families, and $\min$ and $\max$ for the smaller and the larger of two numbers.

**Theorem.** If $Q$ is $P$ with each fiber rotated by an independent random noise angle (so $Q$ is the less ordered family) and $\mathrm{OOP}_P > 0$, then

$$\mathrm{COOP}_c = \frac{\min(\mathrm{OOP}_P, \mathrm{OOP}_Q)}{\max(\mathrm{OOP}_P, \mathrm{OOP}_Q)} .$$

## Depends on

- [Orientational and co-orientational order parameters of planar fibers](orientational-and-co-orientational-order.md)

## Proof depends on

- [Orientational and co-orientational order parameters of planar fibers](orientational-and-co-orientational-order.md)

## Expansion

*Noisy-correlated.* Write $\varphi^Q_i = \varphi^P_i - \theta_i$ with $\theta_i$ independent of $\varphi^P_i$ and directors aligned, so $\langle \sin 2\theta_i\rangle = 0$, $\mathrm{COOP} = \langle\cos 2\theta_i\rangle$, $\mathrm{OOP}_P = \langle \cos 2\varphi^P_i\rangle$. Then $\langle \cos 2(\varphi^P_i - \theta_i)\rangle = \langle\cos 2\varphi^P_i\rangle\langle \cos 2\theta_i\rangle + \langle \sin 2\varphi^P_i\rangle \langle \sin 2\theta_i \rangle$, so $\mathrm{OOP}_Q = \mathrm{OOP}_P \cdot \mathrm{COOP}_c$; solving and using $\mathrm{OOP}_Q \le \mathrm{OOP}_P$ gives the ratio.

## Sources

- N. K. Drew, M. A. Eagleson, D. B. Baldo, K. K. Parker, A. Grosberg, "Metrics for assessing cytoskeletal orientational correlations and consistency", *PLoS Computational Biology* 11(4) (2015) e1004190. Theorem 6 (correlated COOP limit), Eqs. (28)–(30). <https://doi.org/10.1371/journal.pcbi.1004190>. PMCID: PMC4388480.
