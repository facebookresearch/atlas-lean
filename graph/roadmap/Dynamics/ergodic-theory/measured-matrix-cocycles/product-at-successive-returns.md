# The induced product equals the product at the return time

Let $T$ preserve a probability measure on $X$, and let $A\subseteq X$ be measurable with positive measure. For $y\in A$, let $r(y)$ be the least integer $n\ge1$ with $T^ny\in A$, or $+\infty$ if there is no such integer. Define $I(y)=T^{r(y)}y$ wherever $r(y)<\infty$. For a positive integer $d$, let $M$ be a measurable family of invertible real $d$-by-$d$ matrices on $X$. Write $P_n(x)=M(T^{n-1}x)\cdots M(x)$ for the $n$-step product, where $n\ge1$, and put $Q(y)=P_{r(y)}(y)$ for $y\in A$ with $r(y)<\infty$. For every $x\in A$ with infinitely many positive visits to $A$ and every integer $k\ge1$, set $r_k(x)=\sum_{j=0}^{k-1}r(I^jx)$, with $I^0x=x$. Then

$$
Q(I^{k-1}x)\cdots Q(x)=P_{r_k(x)}(x).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Frédéric Paulin, Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables, Université Paris-Saclay master’s course, preliminary 2026–27 version, §1.2, equation (11), p. 33, and solution to Exercise E.17(4)(c), p. 76; https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf
