# Borders and periods of words

Let $w = w_0 w_1 \cdots w_{n-1}$ be a word of length $n$ over an alphabet whose letters are compared by a lawful boolean equality. For $0 \le m \le n$ write $w_{<m}$ for its prefix of length $m$, and for $0 < m \le n$ write $\pi(m)$ for the entry at index $m - 1$ of the KMP failure table of $w$. For $m \le n$, the **chain** of $w_{<m}$ is empty if $m = 0$, and if $m > 0$ it is $\pi(m), \pi(\pi(m)), \dots$, continued until it reaches $0$, its last entry. Then:

1. for $0 \le k < n$, the prefix $w_{<k}$ is also a suffix of $w$ (a **proper border** of length $k$) if and only if $d = n - k$ is a **period** of $w$, i.e. $w_i = w_{i+d}$ whenever $i + d < n$;
2. for every $m \le n$, the chain of $w_{<m}$ consists exactly of the lengths $k < m$ of the proper borders of $w_{<m}$;
3. for every $q < n$, $\pi(q + 1)$ is the largest $k$ on the chain of $w_{<q}$ with $w_k = w_q$, plus one, and $\pi(q + 1) = 0$ if there is no such $k$.

## Remarks

The alphabet is any set of letters that can be compared for equality, and positions are counted from $0$. For $m = n$, item 2 says that the border lengths of $w$ form the chain $\pi(n), \pi(\pi(n)), \dots, 0$ obtained by iterating the prefix (failure) function $\pi$; by [the specification of the KMP failure function](../knuth-morris-pratt-algorithm/mk-prefix-table-failure-spec.md), $\pi(m)$ is the length of the longest proper border of $w_{<m}$. In particular the empty prefix is a proper border of every nonempty word, with complementary period $n$, and $\pi(1) = 0$ when $n > 0$.

## Sources

- D. E. Knuth, J. H. Morris Jr. and V. R. Pratt, "Fast Pattern Matching in Strings", SIAM Journal on Computing 6(2) (1977), 323–350, §2, pp. 327–328 (the function $f$, with $f[1] = 0$, and the computation of $f[j+1]$; their one-based $f[m+1]$ is $\pi(m) + 1$ here) and §5, p. 333, equations (5)–(8) (periods, and the shift by a border's complement as a period), doi:10.1137/0206024.
- M. Lothaire, "Combinatorics on Words", Cambridge University Press, 1997, Exercise 1.1.3(a).
