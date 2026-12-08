# n-anacci singularities and ancestor growth rates

Under Lachance's model, where every mating is between nth cousins, this page asks how the smallest singularity of the n-anacci generating function moves as n grows, and how the generation-by-generation growth rate of the number of distinct ancestors depends on the degree of cousinship.

**Model.** In a large biparental population with equal sex ratio, every mating is between $n$th cousins ($n\ge0$; $n=0$ is sibling mating), so each mating pair shares one ancestral pair $g=n+1$ generations earlier. Let $A_t$ be the number of distinct genealogical ancestors of an individual $t$ generations back (Lachance's model). Then

$$A_t=\begin{cases}2^t,&0\le t\le g,\\ 2A_{t-1}-A_{t-g},&t\ge g+1,\end{cases}$$

since each new generation doubles the ancestors except that the pairs shared by cousin matings $g$ generations earlier are counted only once.

For every integer $m\ge1$, let $F_m(z)=z/(1-z-z^2-\dots-z^m)$, the generating function of the $m$-anacci numbers in a complex variable $z$, and let $c_m$ be the singularity of $F_m$ of smallest modulus. So, for $n\ge1$, $c_n$ belongs to $F_n$ and $c_{n+1}$ belongs to $F_{n+1}$. The asymptotic growth rate of the number of ancestors is $r_g=\lim_{t\to\infty}A_t/A_{t-1}$.

**Proposition.** Let $c_n$ be the singularity of $F_n$ of smallest modulus. Then $c_{n+1}<c_n$ and $c_n\to\frac12$. Hence the asymptotic growth rate $r_g=\lim_tA_t/A_{t-1}=1/c_n$ of the number of ancestors increases with the degree of cousinship $n$ and tends to the outbred value $2$.

## Proof idea

The denominator of the generating function of $A_t$ factors through the $n$-anacci polynomial, so $A_t$ grows like $c_n^{-t}$. The smallest root $c_n$ of $1-z-\dots-z^n$ decreases in $n$ because each added term makes the polynomial smaller on $(0,1)$, and $c_n\to\frac12$ since $\sum_{k\ge1}z^k=1$ at $z=\frac12$. For $n=0$ the count stays at $2$ and for $n=1$ it grows linearly ($A_t=2t$), so only $n\ge2$ gives exponential growth below the outbred rate.

## Sources

- E. Heinrich Mora and N. A. Rosenberg, "An $n$th-cousin mating model and the $n$-anacci numbers", The Fibonacci Quarterly 64 (2026), 270–280, <https://doi.org/10.1080/00150517.2025.2581296>. Numbering as in the preprint arXiv:2506.16577v1, <https://arxiv.org/abs/2506.16577v1>: Proposition 4 (Section 5).
