# Positive weights on an obtuse set of edges

Let $V$ and $E$ be finite sets and $B$ a real matrix with rows indexed by $V$ and columns indexed by $E$. Write $B_{:,e}$ for the column of $e \in E$ and $B_{:,S}$ for the matrix of the columns in $S \subseteq E$. Let $x \in \mathbb R^E$ and $w \in \mathbb R^V$, and let $D(x) = \mathrm{diag}(\sin x_e)$ be the [sine matrix](../../coupled-oscillators/phase-sine-matrix.md) of $x$. Let $S \subseteq E$ satisfy three conditions:

- (a) $\sin x_e\,\sin x_{e'}\,B_{:,e}^{\top}B_{:,e'} \le 0$ for all distinct $e, e' \in S$ with $\sin x_e \ne 0$ and $\sin x_{e'} \ne 0$, that is, the vectors $\sin(x_e)\,B_{:,e}$ with $e \in S$ have pairwise nonpositive inner products;
- (b) $w^{\top}B_{:,e}\,\sin x_e > 0$ for every $e \in S$;
- (c) $w$ lies in the range of $B_{:,S}$, the span of the columns of $B$ in $S$.

Let $C = B_{:,S}\,D_{S,S}(x)$, the matrix with the columns $\sin(x_e)\,B_{:,e}$ for $e \in S$, and let $C^{\dagger}$ be its [Moore–Penrose inverse](../../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/moore-penrose/moore-penrose.md). Then:

- $C^{\top}C$ is invertible, and $C^{\dagger} = (C^{\top}C)^{-1}C^{\top}$;
- $\delta_S = C^{\dagger}w$ is the unique solution in $\mathbb R^S$ of $C\,\delta_S = w$, and every entry of $\delta_S$ is positive;
- the weights $\delta \in \mathbb R^E$ that equal $\delta_S$ on $S$ and $0$ outside $S$ satisfy $\delta \ge 0$ and $B\,D(x)\,\delta = w$.

The set $S$ may be empty: condition (c) then says that $w = 0$, and $\delta = 0$.

For a phase-locked state of a Kuramoto network, $B$ is the incidence matrix of the network, $x$ the phase differences on its edges and $w$ the centered natural frequencies, as in [Phase-locked trajectories of a Kuramoto network](phase-locked-trajectories-of-a-kuramoto-network.md).

## Sources

- T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator networks", Nature Communications 13 (2022), 4721, Results, "Feasible functional patterns in positive networks", conditions (i.a)–(i.c) and Eq. (6), <https://doi.org/10.1038/s41467-022-31733-2>, PMCID PMC9372149, for Problem (5), with $B$ the oriented incidence matrix of an undirected graph and $w$ the centered natural frequencies.
