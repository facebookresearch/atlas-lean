# One-species exclusion for stable communities

This page concerns Lotka–Volterra systems of many interacting species. It asks whether two communities that each support a strictly stable equilibrium can differ only by the presence or absence of a single species.

**Model.** For $N$ species with populations $p_i\ge0$,

$$p_i'=p_i\Bigl(a_i-\sum_{j=1}^NB_{ij}p_j\Bigr),\qquad i\in\mathcal N=\{1,\dots,N\},$$

where $a_i$ is the constant intrinsic growth rate of species $i$ and $B_{ij}$ is the constant coefficient of the effect of species $j$ on the growth of species $i$. An *equilibrium* is a vector $\bar p\ge0$ with $a_i=(B\bar p)_i=\sum_{j=1}^NB_{ij}\bar p_j$ whenever $\bar p_i>0$. The support of an equilibrium $\bar p\ge0$ is its *community* $\mathcal I=\{i:\bar p_i>0\}$. For $\mathcal I\subseteq\mathcal N$, $B_{\mathcal I\mathcal I}$ is the principal submatrix of $B$ with rows and columns in $\mathcal I$, and $\mathrm{diag}(\bar p_{\mathcal I})$ is the diagonal matrix with diagonal entries $\bar p_i$, $i\in\mathcal I$. A square matrix is *stable* if every eigenvalue has negative real part. $\bar p$ is *internally stable* if the community matrix $-\mathrm{diag}(\bar p_{\mathcal I})B_{\mathcal I\mathcal I}$ is stable, and *strictly stable* if moreover $a_i-(B\bar p)_i<0$ for all $i\notin\mathcal I$ (no absent species can invade). A *strictly stable community* is a community that supports a strictly stable equilibrium.

**Theorem.** No two strictly stable communities differ by exactly one species.

## Sources

- Won Eui Hong and Robert L. Pego, "Exclusion and multiplicity for stable communities in Lotka-Volterra systems", arXiv:2102.00611 (2021), Theorem 3.3, <https://doi.org/10.48550/arXiv.2102.00611>.
