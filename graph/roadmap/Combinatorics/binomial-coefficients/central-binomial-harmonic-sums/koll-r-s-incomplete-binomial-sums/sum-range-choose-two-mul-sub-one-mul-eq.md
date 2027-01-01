# Kollár's recursion for incomplete binomial sums with top index $2n-1$

Let
$(a_k)_{k \ge 0}$ be a sequence of real numbers, let $n$ be a positive integer, and let $m \in \mathbb{N}$ (with $\binom{2n-1}{k} = 0$ for $k > 2n - 1$). Then

$$\sum_{k=0}^{m} \binom{2n-1}{k} a_k =
\sum_{k=0}^{m} \binom{2n-2}{k} (a_k + a_{k+1}) - \binom{2n-2}{m} a_{m+1}.$$

## Sources

- Richard Kollár, *Incomplete Finite Binomial Sums of Harmonic Numbers*, J. Integer Seq. 27 (2024), Article 24.2.1, Corollary 2 (equation (8)), <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kollar/kollar6.html>.

The source assumes $m \le n$; the general case is derived here.
