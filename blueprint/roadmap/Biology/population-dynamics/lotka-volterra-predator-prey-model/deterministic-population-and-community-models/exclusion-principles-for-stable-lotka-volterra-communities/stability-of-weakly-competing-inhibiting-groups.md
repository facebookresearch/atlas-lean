# Stability of weakly competing, inhibiting groups

This page concerns competitive Lotka–Volterra systems in which some groups of species compete weakly among themselves but strongly inhibit outsiders. It asks when each such group supports a strictly stable equilibrium, which is how a system can have many stable communities.

**Model.** For $N$ species with populations $p_i\ge0$,

$$p_i'=p_i\Bigl(a_i-\sum_{j=1}^NB_{ij}p_j\Bigr),\qquad i\in\mathcal N=\{1,\dots,N\},$$

where $a_i$ is the constant intrinsic growth rate of species $i$ and $B_{ij}$ is the constant coefficient of the effect of species $j$ on the growth of species $i$. An *equilibrium* is a vector $\bar p\ge0$ with $a_i=(B\bar p)_i=\sum_{j=1}^NB_{ij}\bar p_j$ whenever $\bar p_i>0$. The support of an equilibrium $\bar p\ge0$ is its *community* $\mathcal I=\{i:\bar p_i>0\}$, and the community *supports* $\bar p$. A solution $p(t)$ has the same support as $\bar p$ if $p_i>0$ exactly for $i\in\mathcal I$. For $\mathcal I\subseteq\mathcal N$, $B_{\mathcal I\mathcal I}$ is the principal submatrix of $B$ with rows and columns in $\mathcal I$, and $\mathrm{diag}(\bar p_{\mathcal I})$ is the diagonal matrix with diagonal entries $\bar p_i$, $i\in\mathcal I$. A square matrix is *stable* if every eigenvalue has negative real part. $\bar p$ is *internally stable* if the community matrix $-\mathrm{diag}(\bar p_{\mathcal I})B_{\mathcal I\mathcal I}$ is stable, and *strictly stable* if moreover $a_i-(B\bar p)_i<0$ for all $i\notin\mathcal I$ (no absent species can invade).

**Proposition.** Assume $a_i>0$ and $B_{ij}\ge0$ for all $i,j$, and put $\hat B_{ij}=B_{ij}a_j/B_{jj}$. If each community $\mathcal I$ in a family has weak internal competition ($\sum_{j\in\mathcal I,j\ne i}\hat B_{ij}\le\alpha a_i$ for $i\in\mathcal I$) but strongly inhibits outsiders ($\sum_{j\in\mathcal I}\hat B_{ij}>a_i/(1-\alpha)$ for $i\notin\mathcal I$), with $\alpha\in(0,\frac12)$, then every community in the family supports a strictly stable equilibrium, which attracts all solutions with the same support.

## Sources

- Won Eui Hong and Robert L. Pego, "Exclusion and multiplicity for stable communities in Lotka-Volterra systems", arXiv:2102.00611 (2021), Proposition 5.6, <https://doi.org/10.48550/arXiv.2102.00611>.
