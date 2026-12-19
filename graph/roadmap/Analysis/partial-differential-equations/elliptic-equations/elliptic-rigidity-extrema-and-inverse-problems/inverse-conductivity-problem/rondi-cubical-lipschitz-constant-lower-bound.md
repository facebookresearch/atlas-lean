# Rondi’s lower bound for the Lipschitz constant on cubical partitions

**Theorem (Rondi, p. 68, specialized to dimension three).** Let $\Omega=B_1(0)\subset\mathbb R^3$. For each positive integer $N$, divide each edge of $[-1/2,1/2]^3$ into $\lceil N^{1/3}\rceil$ equal intervals and select the first $N$ open subcubes in lexicographic order of their lower corners. Let $\mathcal A_N$ consist of conductivities that take an independent constant value in $(1/2,3/2)$ almost everywhere on each selected cube and are equal to $1$ almost everywhere elsewhere in $\Omega$. Suppose $C_N$ satisfies

$$
\|\gamma^{(1)}-\gamma^{(2)}\|_{L^\infty(\Omega)}
\le C_N\|\Lambda_{\gamma^{(1)}}-\Lambda_{\gamma^{(2)}}\|_{H^{1/2}(\partial\Omega)\to H^{-1/2}(\partial\Omega)}
$$

for every $\gamma^{(1)},\gamma^{(2)}\in\mathcal A_N$, where $\Lambda_\gamma$ is the Dirichlet-to-Neumann map. There are constants $N_0\in\mathbb N$ and $K_1>0$, independent of $N$ and $C_N$, such that for every $N\ge N_0$,

$$
C_N\ge \frac18\exp(K_1 N^{1/5}).
$$

For $0<\delta<1/2$, the packing has $3^N$ conductivities. At the radius $\varepsilon_0(N)=2\exp(-K_1N^{1/5})$ chosen in Rondi’s proof, the covering bound gives fewer than $3^N$ net points for all sufficiently large $N$. Two maps from distinct packing conductivities are therefore within $\varepsilon_0(N)$ of the same net point. The stability inequality gives $\delta\le 2C_N\varepsilon_0(N)$ for every $0<\delta<1/2$. Taking the supremum over these radii gives the stated bound without using endpoint conductivity values.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)

## Proof depends on

- [Packing of piecewise-constant conductivities on a cubical grid](rondi-cubical-conductivity-packing.md)
- [Covering bound for boundary maps of cube-supported conductivity perturbations](rondi-cube-supported-dtn-covering-bound.md)

## Sources

- L. Rondi, [*A remark on a paper by Alessandrini and Vessella*](https://doi.org/10.1016/j.aam.2004.12.003), Adv. in Appl. Math. 36(1) (2006), 67–69: p. 68, definition of $\mathcal A_N$, stability inequality and Theorem; p. 69, final paragraph of the proof comparing the packing cardinality with the net cardinality.
