# Generating function for ancestor counts

Under Lachance's model, where every mating is between nth cousins, this page gives the ordinary generating function of the number of distinct ancestors of an individual t generations back, and relates it to the generating function of the n-anacci numbers.

**Model.** In a large biparental population with equal sex ratio, every mating is between $n$th cousins ($n\ge0$; $n=0$ is sibling mating), so each mating pair shares one ancestral pair $g=n+1$ generations earlier. Let $A_t$ be the number of distinct genealogical ancestors of an individual $t$ generations back (Lachance's model). Then

$$A_t=\begin{cases}2^t,&0\le t\le g,\\ 2A_{t-1}-A_{t-g},&t\ge g+1,\end{cases}$$

since each new generation doubles the ancestors except that the pairs shared by cousin matings $g$ generations earlier are counted only once. Here $z$ is the variable of a power series, and $n=g-1$.

**Proposition.** $G_g(z)=\sum_{t\ge0}A_tz^t=\dfrac{1+z^g}{1-2z+z^g}=\dfrac{1+z^g}{z(1-z)}F_n(z)$, where $F_n(z)=z/(1-z-z^2-\dots-z^n)$ generates the $n$-anacci numbers.

## Proof idea

Multiplying the recursion by $z^t$ and summing gives the rational generating function; since $1-2z+z^g=(1-z)(1-z-\dots-z^{g-1})$, the denominator factors through the $n$-anacci polynomial.

## Sources

- E. Heinrich Mora and N. A. Rosenberg, "An $n$th-cousin mating model and the $n$-anacci numbers", The Fibonacci Quarterly 64 (2026), 270–280, <https://doi.org/10.1080/00150517.2025.2581296>. Numbering as in the preprint arXiv:2506.16577v1, <https://arxiv.org/abs/2506.16577v1>: Proposition 3 and the factorization after it (Section 4).
