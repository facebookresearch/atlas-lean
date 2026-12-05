# Splitting N-linear isometries into fixed and moving blocks

Write $V=V^N\oplus V'$ and $W=W^N\oplus W'$ using the invariant orthogonal complements. Restriction gives a natural $J$-homeomorphism $\mathcal I(V,W)^N\cong\mathcal I(V^N,W^N)\times\mathcal I(V',W')^N$, where the second factor consists of $N$-linear isometric embeddings.

## Proof sketch

An $N$-linear isometry maps fixed vectors to fixed vectors. Its adjoint is also $N$-linear, so for $v\in V'$ and $w\in W^N$, $\langle fv,w\rangle=\langle v,f^*w\rangle=0$. Thus it maps the moving complement into the moving complement. Conversely the orthogonal sum of the two displayed blocks is an $N$-linear isometry. Restriction and orthogonal sum are continuous in finite-dimensional operator coordinates. Conjugation by $G$ respects the decompositions, so the maps are $J$-equivariant.

## Depends on

- [The invariant complement of N-fixed vectors](../normal-fixed-orthogonal-decomposition.md)
- [The orthogonal representation indexing G-category](../../point-set-universe-models/orthogonal-representation-indexing-g-category.md)

## Sources

- M. A. Mandell and J. P. May, Equivariant orthogonal spectra and S-modules, Memoirs of the AMS 159, no. 755 (2002) — [checked source](https://www.math.uchicago.edu/~may/BOOKS/MM.pdf), proof of Proposition 4.12 p. 81, I(Z,V)^N=I(Z^N,W)×I(Z',V')^N.
