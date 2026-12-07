# Child-Selection instability criterion

This page concerns chemical reaction networks with a parameter-rich kinetic model. It asks whether one square block of the stoichiometric matrix can by itself force the network to have an unstable positive equilibrium for some choice of parameters. The block is built by pairing species with reactions in which they are reactants.

Let $\Gamma=(M,E)$ be a chemical reaction network with species set $M$, reaction set $E$, reactant coefficients $s^j_m\ge 0$, product coefficients $\tilde s^j_m\ge 0$ and stoichiometric matrix $S_{mj}=\tilde s^j_m-s^j_m$. Concentrations evolve by $\dot x=S\,r(x)$, where each rate $r_j$ depends only on the reactants of $j$ and is strictly increasing in each of them for $x>0$. The network is assumed consistent: $S$ has a strictly positive kernel vector. A kinetic model is *parameter-rich* if, at every positive equilibrium $\bar x$, every reactivity matrix $R$ with $R_{jm}>0$ exactly when $s^j_m>0$ (and $R_{jm}=0$ otherwise) is realized as $R_{jm}=r'_{jm}=\partial r_j/\partial x_m(\bar x)$ by some choice of parameters. The Jacobian at $\bar x$ is then $G=SR$. The network *admits instability* if some choice of parameters gives a positive equilibrium whose Jacobian is Hurwitz-unstable, that is, has an eigenvalue with positive real part.

A *$k$-Child-Selection triple* is $\boldsymbol\kappa=(\kappa,E_\kappa,J)$ with $\kappa\subseteq M$, $E_\kappa\subseteq E$, $|\kappa|=|E_\kappa|=k$, and a bijection $J:\kappa\to E_\kappa$ such that $m$ is a reactant of $J(m)$ ($s^{J(m)}_m>0$) for every $m\in\kappa$. Its *Child-Selection matrix* is the $k\times k$ matrix

$$S[\boldsymbol\kappa]_{ml}=\tilde s^{J(l)}_m-s^{J(l)}_m,\qquad m,l\in\kappa,$$

and $R[\boldsymbol\kappa]$ is the $k\times k$ diagonal matrix with entries $R[\boldsymbol\kappa]_{mm}=r'_{J(m)m}$.

**Theorem.** For a network with a parameter-rich kinetic model, if some Child-Selection matrix $S[\boldsymbol\kappa]$ is Hurwitz-unstable, then the network admits instability.

## Expansion

The coefficients of the characteristic polynomial of $G=SR$ expand by Cauchy-Binet into sums over $k$-Child-Selection triples of $\det S[\boldsymbol\kappa]\det R[\boldsymbol\kappa]$-type terms. Parameter richness lets one scale the reactivities $r'_{J(m)m}$ for $m\in\kappa$ to be large and all others small. In this limit the spectrum of $G$ approaches that of $S[\boldsymbol\kappa]$ times a positive diagonal matrix together with $|M|-k$ near-zero eigenvalues, and continuity of polynomial roots transfers instability of the selected block to the full Jacobian.

## Sources

- N. Vassena and P. F. Stadler, "Unstable Cores are the source of instability in chemical reaction networks", *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences* 480(2285) (2024), 20230694, Corollary 14, <https://doi.org/10.1098/rspa.2023.0694> (preprint arXiv:2308.11486).
