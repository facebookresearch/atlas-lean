# Edge and vertex frequencies in stochastic paths with fixed ends

Let $P$ be a nonnegative real matrix on a nonempty finite state set $S$. Each row sums to $1$, and $P^k$ has positive entries for some integer $k\ge1$. Let $\pi$ be a positive vector with $\pi^{\mathsf T}P=\pi^{\mathsf T}$ and $\sum_{s\in S}\pi_s=1$.

Fix $a,b\in S$. For sufficiently large $n$, $(P^n)_{ab}>0$. Give a path $a=x_0,\ldots,x_n=b$ probability $\prod_{j=1}^nP_{x_{j-1}x_j}/(P^n)_{ab}$ and write $\mathbb E_n$ for expectation. Let $V_s$ count departures from $s$ and $N_{st}$ count transitions from $s$ to $t$ in the $n$ steps. The limits for states and for edges of positive weight are

$$\lim_{n\to\infty}\frac{\mathbb E_n V_s}{n}=\pi_s\quad(s\in S),\qquad \lim_{n\to\infty}\frac{\mathbb E_n N_{st}}{n}=\pi_s P_{st}\quad(P_{st}>0).$$

## Depends on

- [Walk length generating functions](walk-length-resolvent.md)

## Proof depends on

- [Generating functions of transition-pair totals](edge-traversal-totals.md)
- [Coefficients of walk generating functions for a primitive matrix](primitive-walk-coefficients.md)
- [Leading coefficient terms from dominant poles](../poles-and-periodicity/dominant-pole-leading-terms.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), Cambridge University Press, first edition (2009). Equation (79), pp. 337–338 (path weights); Definitions V.5–V.6 and Note V.31(ii), pp. 341–342; Theorem V.7, proof (vi), p. 345 (eventual nonvanishing); Theorem V.8, paragraph after (92) and (93)–(94), p. 347 (visits counted over outgoing edges and fixed-end path weights); Example V.13 and Proposition V.8, p. 352 (the stochastic fixed-endpoint expectations).
