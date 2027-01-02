# Partitioning positive weights for item pricing

Let $m$ be a positive integer, let $p_1,\ldots,p_m$ be strictly positive real numbers and put $s=\sum_{i=1}^m p_i$. There is a partition of $\{1,\ldots,m\}$ into at most $\lceil s\rceil$ blocks such that for every block $B$ and **every** $i\in B$,

$$
\sum_{k\in B\setminus\{i\}} p_k \le 1.
$$

An empty sum counts as zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, *The Menu-Size Complexity of Revenue Approximation* (extended abstract at STOC 2017; journal DOI 10.1016/j.geb.2021.03.001). [Authors’ version, arXiv:1604.06580v4](https://arxiv.org/abs/1604.06580v4), Lemma 3.1 (p. 31) and its application in the proof of Theorem 1.3 (p. 29). The lemma prints $m\in\mathbb{R}_+$ but indexes the weights by $[m]$. This statement takes $m$ in the domain of that notation, the positive integers (Definition 2.1, p. 9).
