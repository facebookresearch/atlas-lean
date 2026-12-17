# d-gap and prefix-sum transforms

Let $\mathbb{N} = \{0, 1, 2, \dots\}$ be the natural numbers, and let $a \dot{-} b = \max(a - b, 0)$ denote truncated natural-number subtraction (which agrees with integer subtraction $a - b$ whenever $b \le a$).

- **d-gap transform.** For a finite list $L = (d_1, \dots, d_m)$ of natural numbers ($m \ge 0$), define $\mathrm{gaps}(L)$ as the list of length $m$ given by $\mathrm{gaps}(()) = ()$ for $m = 0$, and for $m \ge 1$ by $\mathrm{gaps}(d_1, \dots, d_m) = (g_1, \dots, g_m)$ where

    $$
    g_1 = d_1, \qquad g_k = d_k \dot{-} d_{k-1} \quad (2 \le k \le m).
    $$

- **Prefix-sum transform.** For a finite list $G = (g_1, \dots, g_m)$ of natural numbers ($m \ge 0$), define $\mathrm{prefixSums}(G)$ as the list of length $m$ given by $\mathrm{prefixSums}(()) = ()$ for $m = 0$, and for $m \ge 1$ by $\mathrm{prefixSums}(g_1, \dots, g_m) = (s_1, \dots, s_m)$ where

    $$
    s_k = \sum_{j=1}^{k} g_j \quad (1 \le k \le m).
    $$

## Sources

- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, p. 22 (first-order differences, or d-gaps, of sorted document identifiers).
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008; online edition of 1 April 2009), Section 5.3, Table 5.3, p. 96 (gaps between sorted document identifiers, with the first identifier unchanged).
