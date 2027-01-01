# Isothermal theorem for every set of mutants, "if" direction

Let $N\ge1$, let $V$ be a set of $N$ vertices, and let $W=(w_{ij})_{i,j\in V}$ be a real matrix with nonnegative entries that is doubly stochastic: every row sum is $1$, and so is the temperature $\sum_iw_{ij}$ of every vertex $j$. Suppose that $W$ is irreducible: for all $i,j\in V$ some power $W^k$ has $(W^k)_{ij}>0$.

**Theorem.** For every $r>0$, including $r=1$, the [absorption equations](is-fixation-function.md) of the Moran process on $W$ with mutant fitness $r$ have a solution, and every solution $\varphi$ satisfies

$$
\varphi(S)=\rho_N(r,|S|)\quad\text{for every }S\subseteq V,
$$

where $\rho_N(r,k)$ is the [fixation probability](../../population-genetics/moran-model/moran-fixation.md) from $k$ mutants in a well-mixed population of size $N$: $\rho_N(r,k)=(1-r^{-k})/(1-r^{-N})$ for $r\ne1$, and $\rho_N(1,k)=k/N$. In particular, $\frac1N\sum_{v\in V}\varphi(\{v\})=\rho_N(r,1)$ for a single mutant at a uniformly random vertex.

For a single random mutant and $r\ne1$, see also the [isothermal theorem, "if" direction](average-fixation-eq-moran-fixation.md). The equivalence with equal temperatures, for $r\ne1$, is on [Isothermal theorem for every initial set of mutants](../../population-genetics/moran-model/isothermal-theorem-for-evolutionary-graphs.md).

## Remarks

Adlam and Nowak state the theorem, after Lieberman, Hauert and Nowak, for doubly stochastic $W$ and a mutant placed at a uniformly random vertex (Supplementary Information, Theorem 1.1). The hypothesis that $W$ is irreducible is added here. The values for every set $S$, the case $r=1$ and the existence of a solution are proved here.

## Sources

- B. Adlam, M. A. Nowak, "Universality of fixation probabilities in randomly structured populations", Scientific Reports (2014), <https://doi.org/10.1038/srep06692> (PMC4209402).
- E. Lieberman, C. Hauert, M. A. Nowak, "Evolutionary dynamics on graphs", Nature 433 (2005) 312–316, <https://doi.org/10.1038/nature03204>.
