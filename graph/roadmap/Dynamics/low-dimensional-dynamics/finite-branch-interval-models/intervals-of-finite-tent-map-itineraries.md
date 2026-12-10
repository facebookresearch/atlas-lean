# Intervals of finite tent-map itineraries

Let $a>2$ and let $K_n$ be the $n$-step survival set of $T_a$. Start with $J_{\varnothing}=[0,1]$. For a finite binary word $w$, let $0w$ and $1w$ denote the words formed by placing one digit before $w$. Define

$$
J_{0w}=\{y/a:y\in J_w\},\qquad J_{1w}=\{1-y/a:y\in J_w\}.
$$

For every $n\ge 0$, the set $K_n$ is the union of the $2^n$ intervals $J_w$ with $|w|=n$. These intervals are closed, pairwise disjoint and each has length $a^{-n}$. Both $J_{0w}$ and $J_{1w}$ map onto $J_w$ under $T_a$. The endpoints at level $n$ are exactly the points that $T_a^n$ sends to $0$ or $1$; all these endpoints belong to the survivor set.

## Depends on

- [The real tent map with slope parameter greater than two](real-tent-map-above-slope-two.md)
- [Finite and infinite survival sets of the tent map](survival-sets-of-the-tent-map.md)
- [Binary strings](../../../Combinatorics/probabilistic-combinatorics/chv-tal-sankoff-constant/binary-string.md)

## Proof depends on

- [The real tent map with slope parameter greater than two](real-tent-map-above-slope-two.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=310), AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.4, pp. 298–299, (11.16)–(11.18) and the endpoint observation after (11.19); p. 301, construction immediately before (11.26).
