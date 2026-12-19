# Divisor bounds and separation for extended resonant blocks

Use the steep analytic data with $F=|f|_{U;r,s}>0$ and indices $\alpha_j$. Take $a=(2n\alpha_1\cdots\alpha_{n-2})^{-1}$ and $b=a/\alpha_{n-1}$. There exist positive $R_0,\varepsilon_*,\varepsilon_0$ and $E\ge4$ with the following properties for $0<\varepsilon<\varepsilon_0$.

On each action ball $B\subset U$ of radius $2R_0\varepsilon^b$, use the [resonant block cover](resonant-block-cover.md) with $K=(\varepsilon_*/\varepsilon)^a$, $\rho=R_0\varepsilon^b/n$, $q_n=0$ and, for $1\le j<n$,

$$
q_j=n\prod_{i=j}^{n-2}\alpha_i-j,\qquad
\lambda_j=\frac{w}{2\sqrt{2}(6EK)^{q_j}}.
$$

The empty product is one. For each maximal $K$-lattice $\Lambda$ of rank $j$ in that range let $d_\Lambda=\delta_\Lambda/M$ and $\gamma_\Lambda=(EK)^{q_j-q_{j+1}}\delta_\Lambda$. At $J\in B_\Lambda\cap B^{-\rho}$ take the connected component of $J$ in

$$
Z_\Lambda\cap B^{-\rho}\cap\{I:\operatorname{dist}(I,J+L_\Lambda)<d_\Lambda\}.
$$

The extended block $E_\Lambda$ is the union of those components. For each $k\in\mathbb Z^n\setminus\Lambda$ with $|k|_1\le K$,

$$
|k\cdot\omega(I)|\ge
\begin{cases}
\gamma_\Lambda & I\in B_\Lambda,\\
\gamma_\Lambda/2 & I\in E_\Lambda.
\end{cases}
$$

At rank $n-1$ the full $\gamma_\Lambda$ also works on the extension. On $B_0$ the lower bound is $\lambda_1$ for every $0<|k|_1\le K$. Moreover for any distinct maximal $K$-lattice $\Lambda'$ of the same rank as $\Lambda$,

$$
\overline{E_\Lambda}\cap Z_{\Lambda'}=\varnothing.
$$

## Depends on

- [Analytic action–angle data](analytic-action-angle-data.md)
- [Resonant blocks, lattice volumes and zone widths](resonant-block-cover.md)

## Proof depends on

- [Confinement in a fast drift plane](fast-drift-plane-confinement.md), applied to a wider zone after projection onto that plane.

## Sources

- M. Guzzo, L. Chierchia and G. Benettin, [*The Steep Nekhoroshev’s Theorem*](https://arxiv.org/pdf/1403.6776v1#page=15), [Communications in Mathematical Physics 342 (2016)](https://doi.org/10.1007/s00220-015-2555-x), §§1.C–2.2, (6)–(20), (42)–(44); §2.3, (58) and Lemmas 2.2–2.3, pp. 13–21. In Lemma 2.3 the closure belongs to the extended block, not the other zone.
