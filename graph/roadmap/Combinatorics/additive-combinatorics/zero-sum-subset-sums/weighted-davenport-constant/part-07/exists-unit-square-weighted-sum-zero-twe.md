# Signed criterion for a unit-square-weighted zero sum modulo $25$

On any finite set of
indices of a sequence in $\mathbb{Z}/25\mathbb{Z}$, there is a zero sum with unit-square weights
if and only if a choice of signs makes the following sum zero modulo $5$: if every indexed
term is a multiple of $5$, take the signed sum of the quotients by $5$ of their representatives
in $\{0,\ldots,24\}$; otherwise, take the signed sum of the indexed terms' residues modulo $5$.
The signs are encoded by booleans, with `true` denoting $-1$ and `false` denoting $1$.
