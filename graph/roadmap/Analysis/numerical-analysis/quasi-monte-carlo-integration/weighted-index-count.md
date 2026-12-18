# Weighted count of tuples of powers below a product bound

For integers $k,n\ge1$, choose integer bases $b_1,\ldots,b_k\ge2$. For $1\le i\le k$ let $w_i$ be a nonnegative real-valued function on the nonnegative integers with $w_i(0)\le1$ and $w_i(j)\le c_i$ for every $j\ge1$, where $c_i\ge0$ is real. Then

$$
\sum_{\substack{j_1,\ldots,j_k\ge0\\ b_1^{j_1}\cdots b_k^{j_k}\le n}}
\prod_{i=1}^k w_i(j_i)
\le \frac{1}{k!}\prod_{i=1}^k\left(\frac{c_i\log n}{\log b_i}+k\right).
$$

The indices are integers and $\log$ is the natural logarithm. Coprimality is not required.

## Sources

- H. Faure and C. Lemieux, [*Low-discrepancy sequences: Atanassov’s methods revisited*](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf), Math. Comput. Simulation 132 (2017), 236–256, in-press version, §2, Lemma 3, (2), p. 3, and the distinction between (2) and (3), p. 4.
