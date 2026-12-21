# Agreement of two label maps on positively correlated bit strings

Let $F,G$ map $n$ independent uniform signs into the same finite alphabet. From the first
word form the second by independently preserving each sign with probability $(1+r)/2$,
where $0\le r\le1$. If $P$ is the probability of equal labels and $u_c,v_c$ are the two
uniform marginal label probabilities, then $P^2\le(\sum_c u_c^q)(\sum_c v_c^q)$ for
$q=2/(1+r)$. When both label distributions are uniform on $m>0$ symbols this gives
$P\le m^{-(1-r)/(1+r)}$. The two maps need not be identical.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, The Small-Set Expansion Theorem, p. 264 (compare Corollary 9.8, p. 254), bounds joint membership in one set. Exercise 9.13, p. 272, asks about self-agreement for one unbiased labeling. The comparison for two maps with arbitrary marginals is proved here.
