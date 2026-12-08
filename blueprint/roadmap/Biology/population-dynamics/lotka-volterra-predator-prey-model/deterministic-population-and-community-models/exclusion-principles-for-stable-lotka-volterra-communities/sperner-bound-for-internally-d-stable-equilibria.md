# Sperner bound for internally D-stable equilibria

This page concerns Lotka–Volterra systems on $N$ species. It asks how the communities that support strictly stable, internally $D$-stable equilibria are ordered by inclusion, and how many such equilibria one system can have.

**Model.** For $N$ species with populations $p_i\ge0$,

$$p_i'=p_i\Bigl(a_i-\sum_{j=1}^NB_{ij}p_j\Bigr),\qquad i\in\mathcal N=\{1,\dots,N\},$$

where $a_i$ is the constant intrinsic growth rate of species $i$ and $B_{ij}$ is the constant coefficient of the effect of species $j$ on the growth of species $i$. An *equilibrium* is a vector $\bar p\ge0$ with $a_i=(B\bar p)_i=\sum_{j=1}^NB_{ij}\bar p_j$ whenever $\bar p_i>0$. The support of an equilibrium $\bar p\ge0$ is its *community* $\mathcal I=\{i:\bar p_i>0\}$. For $\mathcal I\subseteq\mathcal N$, $B_{\mathcal I\mathcal I}$ is the principal submatrix of $B$ with rows and columns in $\mathcal I$, and $\mathrm{diag}(\bar p_{\mathcal I})$ is the diagonal matrix with diagonal entries $\bar p_i$, $i\in\mathcal I$. A square matrix is *stable* if every eigenvalue has negative real part.

$\bar p$ is *internally stable* if the community matrix $-\mathrm{diag}(\bar p_{\mathcal I})B_{\mathcal I\mathcal I}$ is stable, and *strictly stable* if moreover $a_i-(B\bar p)_i<0$ for all $i\notin\mathcal I$ (no absent species can invade). An equilibrium is *internally $D$-stable* if $-DB_{\mathcal I\mathcal I}$ is stable for every diagonal matrix $D$ with positive diagonal entries. A *stable community* is a community that supports a strictly stable equilibrium, and it is internally $D$-stable if that equilibrium is. A family of sets is an *antichain under inclusion* if no set in it contains another. $\binom{N}{k}$ is the number of $k$-element subsets of an $N$-element set, and $\lfloor N/2\rfloor$ is the largest integer not greater than $N/2$.

**Theorem.** Internally $D$-stable stable communities form an antichain under inclusion, so a Lotka–Volterra system on $N$ species has at most $\binom{N}{\lfloor N/2\rfloor}$ strictly stable, internally $D$-stable equilibria.

## Expansion

Sperner's lemma bounds the size of an antichain of subsets of an $N$-set. The source constructs systems with more than $2^{N/2}$ strictly stable equilibria, and, by partitioning the species into sets of three mutual rivals, systems with $n\cdot3^{m-1}$ of them when $N=3(m-1)+n$ for an integer $m$ and $n\in\{2,3,4\}$, which is of order $3^{N/3}$. These counts are exponentially smaller than the Sperner bound, and the source states that it does not know whether that bound is sharp.

## Sources

- Won Eui Hong and Robert L. Pego, "Exclusion and multiplicity for stable communities in Lotka-Volterra systems", arXiv:2102.00611 (2021), Corollary 4.3, <https://doi.org/10.48550/arXiv.2102.00611>.
