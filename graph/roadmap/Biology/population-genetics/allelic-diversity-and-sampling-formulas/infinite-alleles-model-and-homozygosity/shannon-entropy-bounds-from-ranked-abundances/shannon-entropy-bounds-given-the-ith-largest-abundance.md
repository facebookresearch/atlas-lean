# Shannon entropy bounds given the i-th largest abundance

Let $2 \le i \le n$. A ranked
frequency vector of length $n$ is a vector $p = (p_0, \dots, p_{n-1})$ of reals, indexed from $0$,
with $p_0 \ge p_1 \ge \dots \ge p_{n-1} \ge 0$ and $\sum_j p_j = 1$; its $i$-th largest entry is
$p_{i-1}$. Its Shannon entropy is $H(p) = \sum_j h(p_j)$, where $h(x) = -x \cdot \log x$,
$h(0) = 0$ and $\log$ is the natural logarithm. For real $x$ put

$$H_{\max}(x, n) = \begin{cases}
i \cdot h(x) + (n - i) \cdot h\!\left(\dfrac{1 - i \cdot x}{n - i}\right), & x \ge 1/n, \\
(i - 1) \cdot h\!\left(\dfrac{1 - (n - i + 1) \cdot x}{i - 1}\right) + (n - i + 1) \cdot h(x),
& x < 1/n,
\end{cases}$$

$$H_{\min}(x) = h\bigl(1 - (i - 1) \cdot x\bigr) + (i - 1) \cdot h(x),$$

where for $i = n$ the term $(n - i) \cdot h\bigl((1 - i \cdot x)/(n - i)\bigr)$ is $0$, as its
factor $n - i$ is $0$ (Lean also reads $(1 - i \cdot x)/0$ as $0$); for $i = n$ the first case
meets $[0, 1/i]$ only at $x = 1/n$. At that endpoint the vector is uniform and
$H_{\max}(1/n,n) = \log n$.

1. Every ranked frequency vector $p$ of length $n$ with $p_{i-1} = x$ satisfies $0 \le x \le 1/i$
   and $H_{\min}(x) \le H(p) \le H_{\max}(x, n)$.
2. For $1/n \le x \le 1/i$, the vector $p'$ of length $n$ with $p'_j = x$ for $j < i$ and
   $p'_j = (1 - i \cdot x)/(n - i)$ for $i \le j < n$ (no such $j$ when $i = n$) is a ranked
   frequency vector with $p'_{i-1} = x$ and
   $H(p') = i \cdot h(x) + (n - i) \cdot h\bigl((1 - i \cdot x)/(n - i)\bigr)$.
3. For $0 \le x < 1/n$, the vector $p'$ of length $n$ with
   $p'_j = (1 - (n - i + 1) \cdot x)/(i - 1)$ for $j < i - 1$ and $p'_j = x$ for $i - 1 \le j < n$
   is a ranked frequency vector with $p'_{i-1} = x$ and
   $H(p') = (i - 1) \cdot h\bigl((1 - (n - i + 1) \cdot x)/(i - 1)\bigr) + (n - i + 1) \cdot h(x)$.
4. For $0 \le x \le 1/i$, the vector $p''$ of length $n$ with $p''_0 = 1 - (i - 1) \cdot x$,
   $p''_j = x$ for $1 \le j < i$ and $p''_j = 0$ for $i \le j < n$ is a ranked frequency vector
   with $p''_{i-1} = x$ and $H(p'') = H_{\min}(x)$.
5. $H_{\max}(x, n)$ and $H_{\min}(x)$ both tend to $\log i$ as $x$ tends to $1/i$ from below.
6. For every $\varepsilon > 0$ there is $\delta > 0$ such that every ranked frequency vector $p$ of
   length $n$ with $p_{i-1} > 1/i - \delta$ satisfies $\lvert H(p) - \log i \rvert < \varepsilon$:
   as the $i$-th largest entry tends to $1/i$, the entropy is forced to $\log i$, and for $i = 2$,
   as $p_1$ tends to $1/2$, to $\log 2$.

So, for every $x \in [0, 1/i]$, $H_{\max}(x, n)$ and $H_{\min}(x)$ are the largest and the
smallest entropy of a ranked frequency vector of length $n$ whose $i$-th largest entry is $x$.

## Sources

- M. L. Morrison and N. A. Rosenberg, "Mathematical bounds on Shannon entropy given the abundance of the ith most abundant taxon", *Journal of Mathematical Biology* 87 (2023), article 76, <https://doi.org/10.1007/s00285-023-01997-3> (PMC10603011; Theorems 3 and 4, Equations (4) and (5), proofs in Appendix A; Proposition B.4 for the common endpoint and the discussion of Figure 2 for the $i=2$ example).
