# CB component of a positive feedback is unstable

This page concerns the elementary Cauchy-Binet component that is built from an unstable-positive feedback and from the reactivities of its selected reactions. It asks whether the instability of this component depends on the values of those reactivities.

Let $\Gamma=(M,E)$ be a chemical reaction network with species set $M$, reaction set $E$, reactant coefficients $s^j_m\ge 0$, product coefficients $\tilde s^j_m\ge 0$ and stoichiometric matrix $S_{mj}=\tilde s^j_m-s^j_m$. Concentrations evolve by $\dot x=S\,r(x)$, where each rate $r_j$ depends only on the reactants of $j$ and is strictly increasing in each of them for $x>0$. At a positive concentration $\bar x$, the *reactivities* are $r'_{jm}=\partial r_j/\partial x_m(\bar x)$, and they are positive exactly when $s^j_m>0$.

A *$k$-Child-Selection triple* is $\boldsymbol\kappa=(\kappa,E_\kappa,J)$ with $\kappa\subseteq M$, $E_\kappa\subseteq E$, $|\kappa|=|E_\kappa|=k$, and a bijection $J:\kappa\to E_\kappa$ such that $m$ is a reactant of $J(m)$ ($s^{J(m)}_m>0$) for every $m\in\kappa$. Its *Child-Selection matrix* is the $k\times k$ matrix

$$S[\boldsymbol\kappa]_{ml}=\tilde s^{J(l)}_m-s^{J(l)}_m,\qquad m,l\in\kappa.$$

The *elementary Cauchy-Binet component* of $\boldsymbol\kappa$ is $G[\boldsymbol\kappa]=S[\boldsymbol\kappa]R[\boldsymbol\kappa]$. Here $R[\boldsymbol\kappa]$ is the $k\times k$ diagonal matrix with entries $R[\boldsymbol\kappa]_{mm}=r'_{J(m)m}$.

A square matrix is *Hurwitz-unstable*, or *unstable*, if it has an eigenvalue with positive real part. A *principal submatrix* of $S[\boldsymbol\kappa]$ keeps the rows and the columns indexed by the same subset of $\kappa$. It is *proper* when that subset is nonempty and different from $\kappa$. An *unstable core* is a Hurwitz-unstable Child-Selection matrix none of whose proper principal submatrices is Hurwitz-unstable. An unstable core $S[\boldsymbol\kappa]$ of size $k$ is an *unstable-positive feedback* if $\operatorname{sign}\det S[\boldsymbol\kappa]=(-1)^{k-1}$. Here $\operatorname{sign}$ is the sign ($+1$, $-1$ or $0$) of a real number.

**Theorem.** Among unstable cores $S[\boldsymbol\kappa]$ of size $k$: for an unstable-positive feedback the associated elementary Cauchy-Binet component $G[\boldsymbol\kappa]=S[\boldsymbol\kappa]R[\boldsymbol\kappa]$ satisfies $\operatorname{sign}\det G[\boldsymbol\kappa]=(-1)^{k-1}$ and is therefore unstable for every choice of positive reactivities.

## Sources

- N. Vassena and P. F. Stadler, "Unstable Cores are the source of instability in chemical reaction networks", *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences* 480(2285) (2024), 20230694, Section 4 (elementary Cauchy-Binet components) and the discussion of the matrix $S_3$, <https://doi.org/10.1098/rspa.2023.0694> (preprint arXiv:2308.11486).
