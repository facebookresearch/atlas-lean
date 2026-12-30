# Exponential moment of the total coalition score

Let $1\le s\le c$ be integers and $0<\varepsilon<1$. Draw the $s$ rows of [Tardos's fingerprint code](tardos-s-fingerprint-code.md) $F_{sc\varepsilon}$, keeping the design parameter $c$ even when $s<c$. Write $k=\lceil\log(1/\varepsilon)\rceil$, $m=100c^2 k$, and $p_i$ for the bias in column $i$.

A randomized rule sees the entire $s\times m$ bit matrix $X$, but not the biases. Its coins are independent of the code. It returns a word $Y$ satisfying the [marking condition](../differential-privacy/marking-feasible.md) for all $s$ rows. For the sum $S$ of the $s$ [Tardos scores](../differential-privacy/tardos-score.md),

$$
S=\sum_{i=1}^{m} Y_i \sum_{j=1}^{s} U(p_i,X_{ji}),
\qquad \mathbb E\!\left[\exp\!\left(-\frac{S}{20c}\right)\right]
< \exp\!\left(-\frac{m}{80c}\right),
$$

where $U$ is the Tardos weight. The expectation includes both the code and the rule's coins. No independence between the output bits is assumed.

## Expansion

Bound the exponential remainder for one column by the remainder for its full weight sum. Then condition on the observed matrix, not the output alone, to pass to several columns. Check the estimate uniformly for $1\le c\le 6$ as well as larger $c$. Check the source for the code and marking conventions before formalization.

## Depends on

- [Tardos's fingerprint code](tardos-s-fingerprint-code.md)
- [Marking condition](../differential-privacy/marking-feasible.md)
- [Tardos score](../differential-privacy/tardos-score.md)
- [Tardos weight](../differential-privacy/tardos-weight.md)

## Proof depends on

- [Mean coalition score in one marked column](tardos-marked-column-mean.md)
- [Mean of a Tardos weight](../differential-privacy/tardos-weight-mean-eq-zero.md)
- [Exponential moment of a Tardos weight](../differential-privacy/tardos-weight-exp-mean-le.md)

## Sources

- G. Tardos, "Optimal probabilistic fingerprint codes", *Journal of the ACM* 55(2), Article 10, 2008, DOI 10.1145/1346330.1346335. The bound here is derived from the definitions on the linked pages.
