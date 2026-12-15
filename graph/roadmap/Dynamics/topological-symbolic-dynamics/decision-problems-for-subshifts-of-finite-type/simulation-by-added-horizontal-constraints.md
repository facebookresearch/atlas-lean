# Simulation by added horizontal constraints

Let $\mathcal{A}$ be a finite alphabet, and let $H\subseteq\mathcal{A}^{\mathbb{Z}}$ be a one-dimensional [subshift of finite type](subshifts-of-finite-type-on-groups.md) containing a non-periodic point. A point $h\in H$ is periodic if there is an integer $p>0$ such that $h_{k+p}=h_k$ for every $k\in\mathbb{Z}$.

For every finite alphabet $\mathcal{B}$ and every two-dimensional subshift of finite type $Y\subseteq\mathcal{B}^{\mathbb{Z}^2}$, there are a finite set $\mathcal{F}$ of forbidden patterns over $\mathcal{A}$ in $\mathbb{Z}^2$, each a map from a finite subset of $\mathbb{Z}^2$ to $\mathcal{A}$ as on the [added horizontal constraints](subshifts-with-added-horizontal-constraints.md) page and integers $m,n$ such that the [subshift with added horizontal constraints](subshifts-with-added-horizontal-constraints.md) $X_{H,\mathcal{F}}$ is an [$(m,n)$th root](roots-of-two-dimensional-subshifts.md) of $Y$. The hypothesis excludes $H=\emptyset$; the alphabet $\mathcal{B}$ and the subshift $Y$ may be empty.

## Depends on

- [Subshifts of finite type on a finitely generated group](subshifts-of-finite-type-on-groups.md)
- [Subshifts with added horizontal constraints](subshifts-with-added-horizontal-constraints.md)
- [Roots of two-dimensional subshifts](roots-of-two-dimensional-subshifts.md)

## Proof depends on

- [Rauzy graphs of one-dimensional subshifts of finite type](rauzy-graphs-of-one-dimensional-sfts.md)
- [Subshifts with added horizontal constraints](subshifts-with-added-horizontal-constraints.md)
- [Roots of two-dimensional subshifts](roots-of-two-dimensional-subshifts.md)

## Expansion

- Prove that if a one-dimensional SFT $H$ contains a non-periodic point, there is an integer $M\geq 1$ such that its [Rauzy graph of order $M$](rauzy-graphs-of-one-dimensional-sfts.md) has a vertex with two distinct directed paths from that vertex to itself (stated without proof in Esnay and Sablik, 2023, Section 2.1, proof of Proposition 2.1)

## Sources

S. J. Esnay and M. Sablik, Parametrization by horizontal constraints in the study of algorithmic properties of $\mathbb{Z}^2$-subshifts of finite type, Discrete and Continuous Dynamical Systems 43, no. 5, 2002–2046, 2023, https://doi.org/10.3934/dcds.2023001; read in arXiv:2203.00434v2: Section 2.1, Proposition 2.1 and its proof.
