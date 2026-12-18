# Coefficients of the weighted autocorrelation polynomial as conditional match probabilities

Let `(π, P)` be a stationary Markov chain on a finite alphabet `V` (`IsStationaryChain`), let
$H = h_1 \cdots h_{m+1}$ be a word of length $m + 1$ whose chain weight
$p = \pi(h_1) \prod_{i=1}^{m} P(h_i, h_{i+1})$ (`markovProb`) is positive, and let $0 \le j \le m$.
In a text of length $n$ drawn from the chain, with positions counted from $0$, take a position $t$
with $t + j + m + 1 \le n$, so that the windows of `H` starting at $t$ and at $t + j$ both lie in
the text. Then `H` occurs at $t$ with probability $p$, it occurs both at $t$ and at $t + j$ with
probability $p\,a_j$, and so, given an occurrence at $t$, a second occurrence starts $j$ positions
later with conditional probability $a_j$. Here $a_j$, the coefficient of $z^j$ in
`markovAutocorrelation P H`, is $\prod_{i=m-j+1}^{m} P(h_i, h_{i+1})$ when the prefix and the
suffix of `H` of length $m + 1 - j$ coincide, and $0$ otherwise. An occurrence is a match at a
starting offset, as `occurrences` counts them; the two copies overlap in $m + 1 - j$ letters, and
$j = 0$ gives $a_0 = 1$, the empty product.

## Sources

- M. Régnier and W. Szpankowski, *On Pattern Frequency Occurrences in a Markovian Sequence*, Algorithmica 22 (1998), 631–649, read in the authors' copy, https://www.cs.purdue.edu/homes/spa/papers/frequency.ps, §2, pp. 5–6: the stationary first-order Markov model (M), Definition 1 with its $H$-conditional generating function (Eq. (2)), and Definition 2 with Eq. (4), $A_H(z) = \sum_{k \in HH} P(H_{k+1}^m \mid H_k^k) z^{m-k}$. The identity for two windows of a finite stationary text is derived here.
