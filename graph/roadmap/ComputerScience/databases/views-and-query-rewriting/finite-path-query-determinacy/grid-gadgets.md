# The two red–green grid structures

In the construction of $R$, the shades of grid letters may be suppressed while retaining their type ($A$ or $B$), orientation, temperature and color. For $m\ge1$, the graph $G_m$ has four distinguished vertices $a,a',b',b$ and vertices $v_{i,j}$ for $0\le i,j\le m$. Its successor pairs are

- $a$ to $a'$, and $b'$ to $b$;
- $a'$ to each $v_{i,j}$, and each $v_{i,j}$ to $b'$;
- $v_{i,j}$ to $v_{i+1,j}$ and to $v_{i,j+1}$ when those vertices exist.

Each such pair carries two edges, one green and one red. From $a$ to $a'$ they carry green $\alpha^C$ and red $\alpha^W$; from $b'$ to $b$ both carry $\omega$. The links from $a'$ carry $x^C,x^W$, and those to $b'$ carry $y^C,y^W$. Cold edges are green and warm edges red. A grid edge carries the orientation of its step, and its type is $A$ if its starting indices have even sum and $B$ otherwise. There are no other edges in $G_m$.

Write $G_m^+$ for the paper's dollar-prefixed $G_m$: it adds to $G_m$ two edges from $v_{m,m}$ to $b'$, labeled green $d^C$ and red $d^W$ in the notation of the grid-to-query map.

## Depends on

- [The map from grid instances to finite path queries](grid-to-query-map.md)
- [Red and green copies of a path query](red-green-requests.md)

## Proof depends on

None.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, Definitions 12.1 and 12.3 and Figure 3, pp. 15:14–15:15.
