# Critical honeycomb strip arch kernel

For an integer $N\ge1$, take rows $0\le j<N$ of the honeycomb lattice.
Its vertices are $U_{i,j}$ and $D_{i,j}$, where $i\in\mathbb Z$; the neighbors
of $U_{i,j}$ are $D_{i,j}$, $D_{i-1,j}$ and $D_{i,j-1}$ whenever present.
Set $\rho=(2+\sqrt{2})^{-1/2}$. For $k\in\mathbb Z$ let $K_N(k)$ be the
sum of $\rho^{\ell}$ over walks from $U_{0,0}$ to $U_{k,0}$ entirely in the
strip, with no repeated vertex and with $\ell$ the number of listed vertices,
including the endpoints. Set $K_N(0)=0$, so the one-vertex return is excluded.

## Depends on

- [Honeycomb adjacency](../adjacent.md)
- [Origin of the honeycomb lattice](../origin.md)
- [Critical activity](../critical-activity.md)

## Sources

- A. Glazman and I. Manolescu, *Self-avoiding walk on $\mathbb Z^2$ with Yang–Baxter weights: universality of critical fugacity and 2-point function*, Ann. Inst. Henri Poincaré Probab. Stat. 56 (2020), 2281–2300, https://doi.org/10.1214/19-AIHP1024, Section 1 (the 2-point function, on the honeycomb lattice when every angle is $\pi/3$) and the proof of Corollary 2.3 (the same function on a strip of $T$ columns), numbered as in arXiv:1708.00395v3. $K_N(k)$ is this function between the boundary points at $U_{0,0}$ and at $U_{k,0}$ for $T=N$; the sum over $k$ there leaves out the empty walk, which is the convention $K_N(0)=0$.
- OpenAI math repository.
