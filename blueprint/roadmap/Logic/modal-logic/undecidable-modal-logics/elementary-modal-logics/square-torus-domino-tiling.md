# Domino systems on square tori

A domino system $\mathcal D=(D,D_H,D_V)$ consists of a finite set $D$ of pieces and two relations $D_H,D_V\subseteq D\times D$, for horizontal and vertical adjacency, respectively. For an integer $m\ge 1$, put $\mathbb Z_m=\{0,\ldots,m-1\}$. A tiling of the square torus $\mathbb Z_m\times\mathbb Z_m$ by $\mathcal D$ is a map $t:\mathbb Z_m\times\mathbb Z_m\to D$ such that for every $i,j\in\mathbb Z_m$,

$$
(t(i,j),t((i+1)\bmod m,j))\in D_H
\qquad\text{and}\qquad
(t(i,j),t(i,(j+1)\bmod m))\in D_V.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, [authors’ copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf): Definition 3.1.2 (p. 89, finiteness of $D$ and tiling by adjacency relations on $\mathbb Z_m\times\mathbb Z_m$).
- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>: Definition 3 (§2.1, p. 144, modulo adjacency on finite tori).
