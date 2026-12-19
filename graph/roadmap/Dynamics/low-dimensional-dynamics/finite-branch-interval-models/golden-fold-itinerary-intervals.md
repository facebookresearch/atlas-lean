# Finite itinerary cells of the golden fold are intervals

**Lemma (Paulin, Exercise E.50(2), p. 165).** Let $r=(1+\sqrt{5})/2$, $a=r^{-2}$, and $b=r^{-1}$. On $[0,1]$, define $G(x)=rx$ for $x<b$ and $G(x)=2-rx$ for $x\ge b$. Set $J_U=[0,a)$, $J_V=[a,b)$, and $J_W=[b,1]$.

For any integer $n\ge 0$ and any word $i_0,\ldots,i_n$ in $\{U,V,W\}$, the set

$$
\{x\in[0,1]:G^k(x)\in J_{i_k}\text{ for every }0\le k\le n\}
$$

is either empty or an interval contained in $J_{i_0}$. Here $G^k$ denotes the $k$-fold iterate, with $G^0$ the identity, and a singleton counts as an interval.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), Exercise E.50(2), p. 165.
