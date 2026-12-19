# Parent choice in the m-step seed-bank model

Fix positive integers $N$ and $m$ and real numbers $b_1,\ldots,b_m\ge 0$ with
$\sum_{j=1}^m b_j=1$. Each generation contains $N$ haploid individuals. Number the
current generation $0$ and count generations backwards.

In the neutral **$m$-step seed-bank model**, individuals choose their parents
independently. An individual in generation $k$ draws a seed age $B$ in
$\{1,\ldots,m\}$ with $\mathbb P(B=j)=b_j$. Given the chosen age $j$, it draws
its parent uniformly from the $N$ individuals of generation $k+j$. Different
individuals may choose the same parent.

## Depends on

- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Uniform distribution on a finite type](../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)

## Proof depends on

None.

## Sources

- I. Kaj, S. M. Krone and M. Lascoux, *Coalescent Theory for Seed Bank Models*,
  [Journal of Applied Probability 38(2) (2001), 285–300](https://www2.math.uu.se/~ingekaj/papers).
  [Authors' version of 22 September 2000](https://www2.math.uu.se/~ingekaj/preprints/sb.pdf),
  §2, pp. 2–3 (reproduction and backward parent choice), p. 4 (uniform slots)
  and p. 5 (age law in Theorem 1).
