# Binary Wang tiles that follow a rational piecewise affine map

Let $U_1,\dots,U_n\subset\mathbb R^2$ be pairwise disjoint closed unit squares with integer corners, and let $f_1,\dots,f_n\colon\mathbb R^2\to\mathbb R^2$ be affine maps $f_i(x)=M_ix+b_i$ with rational entries. Put $U=U_1\cup\dots\cup U_n$ and let $f\colon U\to\mathbb R^2$ be equal to $f_i$ on $U_i$. A point $p\in U$ is *immortal* if $f^k(p)\in U$ for all $k\ge0$.

Let $q\ge1$ be a common denominator of the entries of all $M_i$ and $b_i$, let $\|M_i\|$ be the greatest absolute row sum of $M_i$, and let $C$ be the set of the corners of the squares $U_1,\dots,U_n$. Let $T$ be the set of the [binary Wang prototiles](binary-wang-tilings.md) with top color $a$, left color $(i,s)$, right color $(i,s')$ and bottom colors $c$ and $c'$, for which $1\le i\le n$, $a$ is a corner of $U_i$, $c,c'\in C$, the vectors $s,s'\in\frac1{2q}\mathbb Z^2$ have entries of absolute value at most $\|M_i\|+1$, and

$$
f_i(a)+s=\frac{c+c'}2+s'.
$$

This set is finite and is computed from the maps and the squares. That the squares are closed is used in the proof. The square binary tiling admits a matching assignment from $T$ if and only if $f$ has an immortal point.

## Depends on

- [Binary Wang tilings](binary-wang-tilings.md)

## Proof depends on

- [Sequences in a compact set have convergent subsequences](../../../Topology/topological-spaces/tendsto-subseq.md), for the averages of the rows in the compact set $U$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement in this form and its proof are derived here.
- Jarkko Kari, [*The Tiling Problem Revisited (Extended Abstract)*](https://doi.org/10.1007/978-3-540-74593-8_6), MCU 2007, LNCS 4664, pp. 72–79 (not read; unverified): background, for tilings and piecewise affine maps.
