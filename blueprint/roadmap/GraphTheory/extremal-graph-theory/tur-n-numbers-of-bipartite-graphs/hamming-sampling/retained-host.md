# The retained bipartite Hamming host

For integers $j,r\ge 0$, take two copies of $Q_j=\{0,1\}^j$. A vertex is a pair $(b,x)$ of a side $b\in\{0,1\}$ and a word $x\in Q_j$. Join $(b,x)$ to $(b',y)$ precisely when $b\ne b'$ and their words differ in at most $r$ coordinates. For any subset $S$ of the tagged vertices, let $G_{j,r}(S)$ be the subgraph induced on $S$.

In the sampling construction each tagged vertex is retained independently with probability $p_j=2^{-\beta j}$. Both copies are sampled, even when their word labels agree: for any fixed set $A$ of tagged vertices, $\Pr(A\subseteq S)=p_j^{|A|}$. The radius used for the extremal bound is $r_j=\lfloor\tau j\rfloor$.

## Depends on

- [The entropy window for Hamming sampling](entropy-window.md)

## Sources

- [Binary words](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L12525-L12529)
- [Retention probability](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L14661-L14678)
- [Set Bernoulli law on both sides](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L14790-L14804)
- [Finite-set inclusion probability](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L14917-L14955)
- [Host adjacency](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15958-L15976)
- [Induced host](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L16752-L16754)
- [Choice of radius](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L17594-L17602)
