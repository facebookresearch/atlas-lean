# Equivalent indels are cyclic permutations

Let $R$ be a reference sequence, a word over an alphabet. An [indel call](../../indel-call.md) $(t, p, d)$ has a type $t$, insertion or deletion, a position $p$, the number of letters of $R$ before the indel, and an indel string $d$. It is [valid](../../is-valid.md) on $R$ when $d$ is nonempty and either $t$ is insertion and $p \le |R|$, or $t$ is deletion and $d = R[p+1..p+|d|]$ (letters of $R$ numbered from $1$; the source prints the position $p + 1$ of the first inserted or deleted letter). Its [alternate sequence](../../alt.md) is $R[1..p]\,d\,R[p+1..]$ for an insertion and $R[1..p]\,R[p+|d|+1..]$ for a deletion. Two calls are [equivalent](../../equivalent.md) when both are valid, they have the same type and length, and they have the same alternate sequence. The [region of equivalence](../../region-of-equivalence.md) of a call is the set of the positions of the calls equivalent to it.

**Theorem.** Let $x = (t, p, d)$ be a call valid on $R$. Then there are positions $a \le p \le b$ and a word $d_1$ such that:

1. the region of equivalence of $x$ is the interval $[a, b]$, and the [UPS coordinate](../../ups-coordinate.md) of $x$ is $(t, d_1, a, b)$;
2. a call $y$ is equivalent to $x$ if and only if its type is $t$, its position $q$ satisfies $a \le q \le b$, and its indel string is $d_1$ rotated left $q - a$ times; so $d_1$ is the indel string at the left end of the region, and every intermediate placement spells a rotation of $d_1$;
3. the indel strings of any two calls equivalent to $x$ are cyclic permutations of one another: each is in the [rotation orbit](../../../../../../Combinatorics/elementary-enumeration/necklaces-over-a-group-with-identity-product/tuple-rotation-orbit.md) of the other;
4. if $y$ and $z$ are equivalent to $x$, at positions $i \le j$, and $S = R[i+1..j]$ is the stretch of $R$ between them, then $y.d\,S = S\,z.d$, and there are words $u$, $v$ and $k \ge 0$ with $y.d = uv$, $z.d = vu$ and $S = (uv)^k u$; in particular this holds for the calls at the two ends $a$ and $b$ of the region;
5. a call $y$ valid on $R$ is equivalent to $x$ if and only if $y$ and $x$ have the same UPS coordinate: the same type, the same interval and the same indel string when placed at the left end of the interval.

## Sources

- M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning System for Indels", Scientific Reports 7 (2017), Theorem 1 and the UPS-indel algorithm, <https://doi.org/10.1038/s41598-017-14400-1>, PMCID: PMC5658412.
- R. C. Lyndon and M.-P. Schützenberger, "The equation $a^M = b^N c^P$ in a free group", Michigan Mathematical Journal 9 (1962), 289–298, <https://doi.org/10.1307/mmj/1028998766>.
