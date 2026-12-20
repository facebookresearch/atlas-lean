# A factorial gcd first occurs at its own factorial threshold

Fix an integer $n\ge 2$. For every positive integer $j$, put $D_n(j)=\gcd(n,j!)$. For a positive integer $d$, put $s(d)=\min\{k\in\mathbb Z_{\ge 1}:d\mid k!\}$. Then for all positive integers $r\le j$,

$$D_n(r)=D_n(j)\iff s(D_n(j))\le r.$$

In particular, $s(D_n(j))$ is the first index at which the value $D_n(j)$ occurs. If $D_n(j)=1$, that first index is $1$.

## Depends on

- [Least degree of a monic null polynomial](factorial-threshold.md)

## Proof depends on

- [Least degree of a monic null polynomial](factorial-threshold.md)

## Proof

Set $d=D_n(j)$. If $D_n(r)=d$, then $d\mid r!$, so $s(d)\le r$. Conversely, if $s(d)\le r$, then $d$ divides $s(d)!$ and hence $r!$. Since $d$ also divides $n$, we have $d\mid D_n(r)$. On the other hand, $r\le j$ implies $r!\mid j!$, so $D_n(r)\mid d$. Both gcds are positive, so they are equal. Taking $r=j$ gives $s(d)\le j$, and the equivalence identifies $s(d)$ as the first occurrence.

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, equation (2), p. 3, and §2.2, p. 7, the argument replacing the factorial index by the threshold of its gcd immediately after equation (4).
