# Unique Q-stable equilibrium under VL-stability

This page concerns Lotka–Volterra systems of many interacting species, restricted to a set $\mathcal Q$ of species. It asks how many equilibria inside $\mathcal Q$ resist invasion by the other species of $\mathcal Q$ when the interactions in $\mathcal Q$ are Volterra–Lyapunov stable, and which solutions they attract.

**Model.** For $N$ species with populations $p_i\ge0$,

$$p_i'=p_i\Bigl(a_i-\sum_{j=1}^NB_{ij}p_j\Bigr),\qquad i\in\mathcal N=\{1,\dots,N\},$$

where $a_i$ is the constant intrinsic growth rate of species $i$ and $B_{ij}$ is the constant coefficient of the effect of species $j$ on the growth of species $i$. An *equilibrium* is a vector $\bar p\ge0$ with $a_i=(B\bar p)_i=\sum_{j=1}^NB_{ij}\bar p_j$ whenever $\bar p_i>0$. The support of an equilibrium $\bar p\ge0$ is its *community* $\mathcal I=\{i:\bar p_i>0\}$. The equilibrium is *supported in* $\mathcal Q\subseteq\mathcal N$ if $\mathcal I\subseteq\mathcal Q$. A solution $p(t)$ has support $\mathcal Q$ if $p_i>0$ exactly for $i\in\mathcal Q$. For $\mathcal I\subseteq\mathcal N$, $B_{\mathcal I\mathcal I}$ is the principal submatrix of $B$ with rows and columns in $\mathcal I$, and $\mathrm{diag}(\bar p_{\mathcal I})$ is the diagonal matrix with diagonal entries $\bar p_i$, $i\in\mathcal I$. A square matrix is *stable* if every eigenvalue has negative real part. A square matrix $A$ is *Volterra–Lyapunov stable* if there is a diagonal matrix $D$ with positive diagonal entries such that $DA+A^TD$ is negative definite.

$\bar p$ is *internally stable* if the community matrix $-\mathrm{diag}(\bar p_{\mathcal I})B_{\mathcal I\mathcal I}$ is stable. For a species $i\notin\mathcal I$, the number $a_i-(B\bar p)_i$ is its *invasion rate*. $\bar p$ is *$\mathcal Q$-stable* for $\mathcal Q\supseteq\mathcal I$ if it is internally stable and $a_i-(B\bar p)_i<0$ for $i\in\mathcal Q\setminus\mathcal I$. The system is *nondegenerate on $\mathcal Q$* if no equilibrium supported in $\mathcal Q$ has an invasion rate equal to zero for a species of $\mathcal Q\setminus\mathcal I$.

**Theorem.** Assume the system is nondegenerate on $\mathcal Q$. If $-B_{\mathcal Q\mathcal Q}$ is Volterra–Lyapunov stable, there is a unique $\mathcal Q$-stable equilibrium supported in $\mathcal Q$, and it attracts every solution whose support is $\mathcal Q$.

Without nondegeneracy, the unique attracting equilibrium supported in $\mathcal Q$ is internally stable and has $a_i-(B\bar p)_i\le0$ for $i\in\mathcal Q\setminus\mathcal I$, but an invasion rate can be zero. For example, with $N=1$, $\mathcal Q=\{1\}$, $B=(1)$ and $a_1=0$, the only equilibrium is $\bar p=0$, and it is not $\mathcal Q$-stable.

## Sources

- Won Eui Hong and Robert L. Pego, "Exclusion and multiplicity for stable communities in Lotka-Volterra systems", arXiv:2102.00611 (2021), Theorem 3.1, <https://doi.org/10.48550/arXiv.2102.00611>.
