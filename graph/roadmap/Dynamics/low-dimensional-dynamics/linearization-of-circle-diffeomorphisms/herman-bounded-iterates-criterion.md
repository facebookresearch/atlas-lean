# Herman's bounded-iterates criterion

Let $r\ge1$ be a real number and $f$ an orientation-preserving $C^r$ diffeomorphism of the circle $\mathbb R/\mathbb Z$ whose rotation number (the class modulo $\mathbb Z$ of $\lim_{n\to\infty}F^n(0)/n$, for a lift $F:\mathbb R\to\mathbb R$ of $f$) has a real representative $\alpha$ with $\alpha\notin\mathbb Q$. Here $C^r$ means the usual $C^r$ when $r$ is an integer, and $C^k$ with $|D^kf(x)-D^kf(y)|\le c\,|x-y|^\theta$ for some constant $c$ and all $x,y$ when $r=k+\theta$ with $k$ an integer and $0<\theta<1$. Write $R_\alpha(x)=x+\alpha$ for the rotation. Then the following are equivalent: there exists an orientation-preserving $C^r$ diffeomorphism $h$ of $\mathbb R/\mathbb Z$ with $h\circ f=R_\alpha\circ h$; the sequence of iterates $(f^n)_{n\ge0}$ is bounded in the $C^r$ topology.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Prove that for an orientation-preserving $C^r$ diffeomorphism $g$ of $\mathbb R/\mathbb Z$, with $r\ge1$ an integer, the set $\{D(g^{-1}\circ R_t\circ g):t\in\mathbb R\}$ is compact in the $C^{r-1}$ topology (Herman 1979, Chapter IV, Remark 1.1, p. 40).
- Prove that if $\sup_{n\ge0}\sup_x|Df^n(x)|<\infty$, then $f$ is $C^0$-conjugate to $R_\alpha$ (Herman 1979, Chapter II, 9).
- Prove that if $\sup_{n\ge0}\sup_x|Df^n(x)|<\infty$, then $\sup_{n\ge0}\sup_x|\log Df^n(x)|<\infty$ (Herman 1979, Chapter IV, 1.2.4, p. 41).
- Prove that for a minimal homeomorphism $\phi$ of $\mathbb R/\mathbb Z$ and a continuous $u$ with $\sup_{n\ge0}\sup_x\bigl|\sum_{i=0}^{n-1}u(\phi^i(x))\bigr|<\infty$, there is a continuous $\psi$ with $u=\psi-\psi\circ\phi$ (Gottschalk and Hedlund; Herman 1979, Chapter IV, Proposition 4.1).
- Prove that for a continuous $\mathbb Z$-periodic $\psi$ with $\log Df=\psi-\psi\circ f$ and the constant $c$ with $\int_0^1e^{\psi(t)+c}\,dt=1$, the map $h(x)=\int_0^xe^{\psi(t)+c}\,dt$ is an orientation-preserving $C^1$ diffeomorphism of $\mathbb R/\mathbb Z$ with $h\circ f=R_\alpha\circ h$ (Herman 1979, Chapter IV, proof of Theorem 6.1.1, p. 49).
- Prove that for an integer $r\ge1$, if $f$ is $C^{r+1}$ and $(f^n)_{n\ge0}$ is bounded in the $C^{r+1}$ topology, then $f\circ g=g\circ R_\alpha$ for an orientation-preserving $C^r$ diffeomorphism $g$ whose $r$-th derivative is Lipschitz (Herman 1979, Chapter IV, Corollary 6.3.2, p. 51).
- Prove that for an orientation-preserving $C^r$ diffeomorphism $g$ of $\mathbb R/\mathbb Z$ whose $r$-th derivative is Lipschitz, $D^{r-1}\log Dg$ is Lipschitz (Herman 1979, Chapter IV, 3.8).
- Prove that for $f$ and $g$ as in the step citing Corollary 6.3.2, $D^r\log(Df\circ g)=(D^r\log Dg)\circ R_\alpha-D^r\log Dg$ almost everywhere (Herman 1979, Chapter IV, proof of Theorem 6.4, pp. 52–53).
- Prove that if $v\in L^\infty(\mathbb R/\mathbb Z)$ and $v\circ R_\alpha-v$ is almost everywhere equal to a continuous function, with $\alpha$ irrational, then $v$ is almost everywhere equal to a continuous function (Herman 1979, Chapter IV, 4.2).
- Prove that a Lipschitz function on $\mathbb R/\mathbb Z$ whose derivative is almost everywhere equal to a continuous function is $C^1$ (Herman 1979, Chapter IV, Lemma 3.10).

## Sources

- Jean-Christophe Yoccoz, [*Conjugaison différentiable des difféomorphismes du cercle dont le nombre de rotation vérifie une condition diophantienne*](https://www.numdam.org/item/ASENS_1984_4_17_3_333_0/), Ann. Sci. ÉNS (4) 17 (1984), 333–359: Section 1, p. 335, the bounded-iterates criterion and its proof for non-integer $r$; the $C^\gamma$ classes of Section 8.2, pp. 348–349.
- M. R. Herman, [*Sur la conjugaison différentiable des difféomorphismes du cercle à des rotations*](https://www.numdam.org/item/PMIHES_1979__49__5_0/), Publ. Math. IHÉS 49 (1979), Chapter IV, the integer-$r$ case.
