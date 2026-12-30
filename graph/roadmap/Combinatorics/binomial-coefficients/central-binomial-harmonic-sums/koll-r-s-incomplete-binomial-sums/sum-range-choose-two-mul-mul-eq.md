# Kollár's recursion for incomplete binomial sums with top index $2n$

Let
$(a_k)_{k \ge 0}$ be a sequence of real numbers let $m \in \mathbb{N}$, and let $n \ge 1$ be a positive integer (with empty sum $0$ at $m = 0$ and $\binom{2n}{k} = 0$ for $k > 2n$). Then

$$\sum_{k=0}^{m} \binom{2n}{k} a_k =
\sum_{k=0}^{m-1} \binom{2n-1}{k} (a_k + a_{k+1}) + \binom{2n-1}{m} a_m.$$

## Sources

- Richard Kollár, *Incomplete Finite Binomial Sums of Harmonic Numbers*, J. Integer Seq. 27 (2024), Article 24.2.1, Corollary 2 (equation (9)), <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kollar/kollar6.html>.

The source assumes $1 \le m \le n$; the cases $m = 0$ and $m > n$ are derived here.
