# A factorial gcd jumps exactly at a fixed point of the threshold map

Fix an integer $n\ge 2$. For positive integers $j$ and $d$, put $D_n(j)=\gcd(n,j!)$ and $s(d)=\min\{k\in\mathbb Z_{\ge 1}:d\mid k!\}$. For every integer $j\ge 2$,

$$D_n(j-1)<D_n(j)\iff s(D_n(j))=j.$$

Here a fixed point means an index left unchanged by the map $j\mapsto s(D_n(j))$. The index $1$ is excluded from the comparison: it is a fixed point because $D_n(1)=s(1)=1$, but it is the initial index of the sequence.

## Depends on

- [Least degree of a monic null polynomial](factorial-threshold.md)

## Proof depends on

- [A factorial gcd first occurs at its own factorial threshold](factorial-gcd-first-occurrence.md)

## Proof

Since $(j-1)!\mid j!$, the positive integer $D_n(j-1)$ divides $D_n(j)$. Thus a strict increase is equivalent to inequality of the two gcds. The first-occurrence identity gives equality exactly when $s(D_n(j))\le j-1$. As $s(D_n(j))\le j$, a strict increase occurs exactly when $s(D_n(j))=j$.

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, equation (2), p. 3, and §2.2, p. 7, the first-occurrence and strict-drop argument immediately after equation (4).
