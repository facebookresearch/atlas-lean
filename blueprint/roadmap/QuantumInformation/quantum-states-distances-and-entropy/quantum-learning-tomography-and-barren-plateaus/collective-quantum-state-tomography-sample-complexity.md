# Sample-efficient collective quantum state tomography

Learning an unknown $d$-dimensional quantum state of rank at most $r$ to trace distance $\varepsilon$ with probability $2/3$, using collective measurements across copies, takes $O(d r / \varepsilon^2)$ copies.

Let $\rho$ be an unknown density operator on $\mathbb{C}^d$ ($d \ge 2$) of rank at most $r \in \{1, \dots, d\}$, and let $\varepsilon \in (0, 1/2)$. A *quantum state tomography algorithm* using $n \ge 1$ copies performs a (possibly collective) POVM on $\rho^{\otimes n}$ and outputs a classical description of a density operator $\hat{\rho}$ such that $\frac{1}{2}\|\hat{\rho} - \rho\|_1 \le \varepsilon$ with probability at least $2/3$.

(O'Donnell–Wright 2016, Theorem 1.1) There exists a collective-measurement algorithm (using the Schur–Weyl decomposition of $(\mathbb{C}^d)^{\otimes n}$ to estimate the spectrum via Keyl's algorithm and the eigenbasis via the empirical Young-diagram estimator) that learns every rank-$r$ density operator $\rho$ on $\mathbb{C}^d$ to trace distance $\varepsilon$ with probability at least $2/3$ using

$$
n = O\!\left(\frac{d r}{\varepsilon^2}\right)
$$

copies (while Haah et al. 2017, Theorem 1 independently obtain $O(d r \ln(d/\varepsilon) / \varepsilon^2)$ copies in trace distance and infidelity).

## Proof sketch

For (1), decompose $(\mathbb{C}^d)^{\otimes n} \cong \bigoplus_{\lambda \vdash n} \mathcal{P}_\lambda \otimes \mathcal{Q}_\lambda$ by Schur–Weyl duality, measure the Young diagram $\lambda$ (Keyl's spectrum estimator), and measure inside $\mathcal{Q}_\lambda$ with a covariant POVM to estimate the eigenbasis; representation-theoretic second-moment bounds on Young diagrams yield expected squared Frobenius error $O(d/n)$, giving trace-distance error $O(\sqrt{dr/n})$ by Cauchy–Schwarz on rank-$r$ states.

## Depends on

- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Trace norm and trace distance](../density-matrices-and-fidelity/trace-norm-and-trace-distance.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Sources

- R. O'Donnell and J. Wright, *Efficient quantum tomography*, Proc. 48th Annual ACM STOC (2016), 899–912, Theorem 1.1. <https://doi.org/10.1145/2897518.2897544>
- J. Haah, A. W. Harrow, Z. Ji, X. Wu and N. Yu, *Sample-optimal tomography of quantum states*, IEEE Trans. Inform. Theory 63 (2017), 5628–5641, Theorem 1. <https://doi.org/10.1109/TIT.2017.2719044>
