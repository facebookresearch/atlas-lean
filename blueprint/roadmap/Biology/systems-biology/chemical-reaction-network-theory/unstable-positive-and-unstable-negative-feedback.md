# Unstable-positive and unstable-negative feedback

This page names two kinds of unstable cores of a chemical reaction network. The two kinds are told apart by the sign of the determinant of the core, compared with the size of the core.

Let $\Gamma=(M,E)$ be a chemical reaction network with species set $M$, reaction set $E$, reactant coefficients $s^j_m\ge 0$, product coefficients $\tilde s^j_m\ge 0$ and stoichiometric matrix $S_{mj}=\tilde s^j_m-s^j_m$.

A *$k$-Child-Selection triple* is $\boldsymbol\kappa=(\kappa,E_\kappa,J)$ with $\kappa\subseteq M$, $E_\kappa\subseteq E$, $|\kappa|=|E_\kappa|=k$, and a bijection $J:\kappa\to E_\kappa$ such that $m$ is a reactant of $J(m)$ ($s^{J(m)}_m>0$) for every $m\in\kappa$. Its *Child-Selection matrix* is the $k\times k$ matrix

$$S[\boldsymbol\kappa]_{ml}=\tilde s^{J(l)}_m-s^{J(l)}_m,\qquad m,l\in\kappa.$$

A square matrix is *Hurwitz-unstable* if it has an eigenvalue with positive real part. A *principal submatrix* of $S[\boldsymbol\kappa]$ keeps the rows and the columns indexed by the same subset of $\kappa$. It is *proper* when that subset is nonempty and different from $\kappa$. An *unstable core* is a Hurwitz-unstable Child-Selection matrix none of whose proper principal submatrices is Hurwitz-unstable. Its *size* is $k$. Here $\operatorname{sign}$ is the sign ($+1$, $-1$ or $0$) of a real number.

**Definition.** An unstable core of size $k$ is an *unstable-positive feedback* if $\operatorname{sign}\det S[\boldsymbol\kappa]=(-1)^{k-1}$ and an *unstable-negative feedback* if $\operatorname{sign}\det S[\boldsymbol\kappa]=(-1)^k$.

## Sources

- N. Vassena and P. F. Stadler, "Unstable Cores are the source of instability in chemical reaction networks", *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences* 480(2285) (2024), 20230694, Definition 19, <https://doi.org/10.1098/rspa.2023.0694> (preprint arXiv:2308.11486).
