# Exclusion for internally D-stable communities

This page concerns Lotka–Volterra systems of many interacting species. It asks whether a community that supports an internally $D$-stable equilibrium can contain a smaller community whose equilibrium resists invasion by the other species of the larger community.

**Model.** For $N$ species with populations $p_i\ge0$,

$$p_i'=p_i\Bigl(a_i-\sum_{j=1}^NB_{ij}p_j\Bigr),\qquad i\in\mathcal N=\{1,\dots,N\},$$

where $a_i$ is the constant intrinsic growth rate of species $i$ and $B_{ij}$ is the constant coefficient of the effect of species $j$ on the growth of species $i$. An *equilibrium* is a vector $\bar p\ge0$ with $a_i=(B\bar p)_i=\sum_{j=1}^NB_{ij}\bar p_j$ whenever $\bar p_i>0$. The support of an equilibrium $\bar p\ge0$ is its *community* $\mathcal I=\{i:\bar p_i>0\}$, and the community *supports* $\bar p$. A *subcommunity* of $\mathcal Q$ is a community contained in $\mathcal Q$. It is *proper* if it differs from $\mathcal Q$. For $\mathcal I\subseteq\mathcal N$, $B_{\mathcal I\mathcal I}$ is the principal submatrix of $B$ with rows and columns in $\mathcal I$, and $\mathrm{diag}(\bar p_{\mathcal I})$ is the diagonal matrix with diagonal entries $\bar p_i$, $i\in\mathcal I$. A square matrix is *stable* if every eigenvalue has negative real part. A *positive diagonal* matrix is a diagonal matrix with positive diagonal entries.

$\bar p$ is *internally stable* if the community matrix $-\mathrm{diag}(\bar p_{\mathcal I})B_{\mathcal I\mathcal I}$ is stable. It is *$\mathcal Q$-stable* for $\mathcal Q\supseteq\mathcal I$ if it is internally stable and $a_i-(B\bar p)_i<0$ for $i\in\mathcal Q\setminus\mathcal I$. An equilibrium is *internally $D$-stable* if $-DB_{\mathcal I\mathcal I}$ is stable for every positive diagonal $D$ (guaranteed, e.g., by diagonal dominance or Volterra–Lyapunov stability).

**Theorem.** If a community $\mathcal Q$ supports an internally $D$-stable equilibrium, no proper subcommunity of $\mathcal Q$ supports a different $\mathcal Q$-stable equilibrium.

Without $D$-stability, a stable community can contain a stable single-species subcommunity.

## Expansion

A $P_0$ matrix is a square matrix whose principal minors are all nonnegative. If $\bar q$ is $D$-stable on $\mathcal Q$ and $\bar p\neq\bar q$ is supported inside $\mathcal Q$, then $x=\bar p-\bar q$ satisfies a sign condition incompatible with $\mathcal Q$-saturation of $\bar p$ by the Fiedler–Pták characterization of $P_0$ matrices (every nonzero $x$ has an index with $x_i\ne0$ and $x_i(Ax)_i\ge0$); $D$-stability of $-B_{\mathcal Q\mathcal Q}$ makes $B_{\mathcal Q\mathcal Q}$ a $P_0$ matrix.

## Sources

- Won Eui Hong and Robert L. Pego, "Exclusion and multiplicity for stable communities in Lotka-Volterra systems", arXiv:2102.00611 (2021), Theorem 3.4, <https://doi.org/10.48550/arXiv.2102.00611>.
