# Row sums of the outer-product Hopfield matrix as sums of independent signs

Let $n, m \ge 1$ and let $x^{(1)}, \dots, x^{(m)} \in \{-1, 1\}^n$ be random patterns whose $mn$ coordinates are independent, each equal to $1$ or $-1$ with probability $1/2$. The outer-product (Hebbian) matrix has entries $T_{ij} = \sum_{\mu=1}^m x^{(\mu)}_i x^{(\mu)}_j$ for $i \ne j$ and $T_{ii} = 0$; it is $n$ times the zero-diagonal Hebbian matrix of the [binary Hopfield network](hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md), whose thresholds are $0$. Pattern $\mu$ is *stable* if $x^{(\mu)}_i (T x^{(\mu)})_i > 0$ for every $i \in \{1, \dots, n\}$, that is, if it is a strict fixed point of that network.

**Lemma.** For $l \in \{1, \dots, m\}$ and $j \in \{1, \dots, n\}$ put $S^{(l)}_j = x^{(l)}_j (T x^{(l)})_j$. Then

$$
S^{(l)}_j = (n - 1) + Z^{(l)}_j, \qquad Z^{(l)}_j = \sum_{r \ne l} \sum_{k \ne j} x^{(l)}_j x^{(l)}_k x^{(r)}_j x^{(r)}_k ,
$$

where $r$ runs over $\{1, \dots, m\}$ and $k$ over $\{1, \dots, n\}$, and for fixed $j$ and $l$ the $(m - 1)(n - 1)$ terms of $Z^{(l)}_j$ are independent random variables, each equal to $1$ or $-1$ with probability $1/2$. When $m = 1$ or $n = 1$ the sum is empty, so $Z^{(l)}_j = 0$ and $S^{(l)}_j = n - 1$. Pattern $l$ is stable exactly when $S^{(l)}_j > 0$ for every $j$, and the probability $P(S^{(l)}_j < 0) = P(Z^{(l)}_j < -(n - 1))$ does not depend on $j$ or $l$.

## Depends on

- [Binary Hopfield associative memory network and Lyapunov energy](hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md)

## Proof depends on

None.

## Sources

- R. J. McEliece, E. C. Posner, E. R. Rodemich and S. S. Venkatesh, The capacity of the Hopfield associative memory, IEEE Trans. Inform. Theory 33 (1987), no. 4, 461–482, Section VIII, p. 472, the decomposition of $S^{(l)}_j$ for the matrix with zeros on the diagonal (the case $g = 1$ there), and Section II, (2.2), p. 465. <https://doi.org/10.1109/TIT.1987.1057328> <https://authors.library.caltech.edu/records/q92rz-95p89>
