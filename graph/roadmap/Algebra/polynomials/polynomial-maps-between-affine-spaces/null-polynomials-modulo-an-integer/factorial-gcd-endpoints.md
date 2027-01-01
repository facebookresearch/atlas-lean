# Endpoints of the factorial gcd sequence

Fix an integer $n\ge 2$. Let $p$ be its least prime divisor and let $s(n)=\min\{k\in\mathbb Z_{\ge 1}:n\mid k!\}$. For each positive integer $j$, put $D_n(j)=\gcd(n,j!)$. Then

$$D_n(j)=1\iff j<p,\qquad D_n(j)=n\iff j\ge s(n).$$

In particular, $p$ is the first index with $D_n(j)>1$, and $s(n)$ is the first index with $D_n(j)=n$. These indices can coincide.

## Depends on

- [Least degree of a monic null polynomial](factorial-threshold.md)

## Proof depends on

- [Least degree of a monic null polynomial](factorial-threshold.md)

## Proof

A prime divisor of $n$ divides $j!$ exactly when it is at most $j$. Thus $n$ and $j!$ have a common prime divisor exactly when $j\ge p$. Also, $D_n(j)=n$ exactly when $n\mid j!$. This first holds at $s(n)$ and holds at every later index because $s(n)!$ divides each later factorial.

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, equation (2), p. 3, and §2.2, p. 7, endpoint identifications in equation (4).
