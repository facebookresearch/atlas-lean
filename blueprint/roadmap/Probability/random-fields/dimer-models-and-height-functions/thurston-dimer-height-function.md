# Thurston height function of a planar bipartite dimer configuration

Every dimer covering of a simply connected planar bipartite graph defines an integer-valued height function on its faces relative to a reference matching, and for a square-grid polyomino defines Thurston's integer height function on the corners of the unit squares.

1. **General simply connected planar bipartite graph:** Let $G = (W \sqcup B, E)$ be a finite connected planar bipartite graph embedded in $\mathbb{R}^2$ such that the union of its bounded faces is simply connected, with face set $F(G)$ and a fixed reference matching $M_0 \in \mathcal{M}(G)$. Associate to any $M \in \mathcal{M}(G)$ its unit **dimer flow** $\omega_M$ on oriented edges of $G$, defined by $\omega_M(w \to b) = 1$ and $\omega_M(b \to w) = -1$ for $(w, b) \in M$, and $\omega_M = 0$ outside $M$. Because both $\omega_M$ and $\omega_{M_0}$ have divergence $+1$ at every $w \in W$ and $-1$ at every $b \in B$, their difference $\omega_M - \omega_{M_0}$ is strictly divergence-free at every vertex (including boundary vertices). Fixing a root face $f_0 \in F(G)$ uniquely defines the integer-valued **relative height function** $h_{M, M_0} : F(G) \to \mathbb{Z}$ with $h_{M, M_0}(f_0) = 0$ by requiring that when a dual edge from face $f_1$ to face $f_2$ crosses a primal edge $e = (w, b)$ with $w$ on the left and $b$ on the right,

$$
h_{M, M_0}(f_2) - h_{M, M_0}(f_1) = \omega_M(w \to b) - \omega_{M_0}(w \to b).
$$

2. **Thurston's canonical integer height function on polyominos:** Let $P$ be a simply connected polyomino of unit squares in $\mathbb{Z}^2$ (checkerboard-colored white and black, so its dual graph is bipartite), and let $V^*(P)$ denote the set of lattice corners of the unit squares of $P$. Fixing $h_M(x_0) = 0$ at a boundary corner $x_0 \in \partial P$, **Thurston's integer height function** $h_M : V^*(P) \to \mathbb{Z}$ of a domino tiling $M$ of $P$ is uniquely determined by requiring that when walking along any unit lattice edge of $P$ with a black square on the left (or white on the right), $h_M$ changes by $+1$ if the edge is not crossed by a domino and changes by $-3$ if it is crossed by a domino (and with opposite signs when white is on the left). Around every unit square, the four corner heights are four consecutive integers, the boundary heights along $\partial P$ are independent of $M$, and for any two tilings $M_1, M_2$ of $P$ we have $h_{M_1} - h_{M_2} = 4\, h_{M_1, M_2}$ when the root face $f_0$ of $h_{M_1, M_2}$ is taken to be the outer face (so that $h_{M_1, M_2}$ vanishes on the boundary corners of $P$).

## Depends on

- [Dimer configuration and partition function on a finite weighted graph](dimer-configuration-and-partition-function.md)

## Proof depends on

- [Dimer configuration and partition function on a finite weighted graph](dimer-configuration-and-partition-function.md)

## Sources

- W. P. Thurston, *Conway's tiling groups*, Amer. Math. Monthly 97 (1990), 757–773, [Taylor & Francis](https://doi.org/10.1080/00029890.1990.11995660), Section 2.
- R. Kenyon, *Conformal invariance of domino tiling*, Ann. Probab. 28 (2000), 759–795, [Project Euclid](https://doi.org/10.1214/aop/1019160260), Section 2.2.
- R. Kenyon, *Lectures on dimers*, in *Statistical Mechanics*, IAS/Park City Math. Ser. 16, Amer. Math. Soc. (2009), 191–230, [AMS](https://doi.org/10.1090/pcms/016/04), Section 4.
