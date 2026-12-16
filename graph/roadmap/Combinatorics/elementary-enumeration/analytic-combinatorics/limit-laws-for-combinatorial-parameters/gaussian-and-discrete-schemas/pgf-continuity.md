# Convergence from probability generating functions

Suppose $p_n(u)=\sum_{k\ge0}p_{n,k}u^k$ and $q(u)=\sum_{k\ge0}q_ku^k$ are PGFs of laws on $\mathbb Z_{\ge0}$. Let $S\subseteq\{|u|\le1\}$ have an accumulation point strictly inside the disk. If $p_n(u)\to q(u)$ for each $u\in S$, then the convergence of the functions is uniform on compact subsets of $|u|<1$. For each integer $k\ge0$,

$$p_{n,k}\longrightarrow q_k,\qquad \sum_{j=0}^{k}p_{n,j}\longrightarrow\sum_{j=0}^{k}q_j.$$

Both of the latter limits are uniform in $k$.

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)

## Proof depends on

- [Series form of the probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf-eq-tsum.md)
- [Vitali's convergence theorem](../../../../../Analysis/complex-analysis/cauchy-theory/sequences-and-normal-families/normal-families/vitali.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Convergence of laws on the nonnegative integers](discrete-law-convergence.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.2.2, Theorem IX.1 and proof through Eq. (10), p. 624; §IX.2.1, Notes IX.2 and IX.4, p. 623; §IX.1, Figure IX.3 (discrete-law row), p. 617](https://ac.cs.princeton.edu/home/AC.pdf).
