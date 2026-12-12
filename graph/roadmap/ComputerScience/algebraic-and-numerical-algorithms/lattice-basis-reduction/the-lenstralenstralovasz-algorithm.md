# The Lenstra–Lenstra–Lovász algorithm

**Setting.** Let $L \subseteq \mathbb{Z}^n$ be a lattice of rank $n$ with a basis $b_1, \dots, b_n \in \mathbb{Z}^n$, and let $B \ge 2$ be a real number with $\|b_i\|^2 \le B$ for $1 \le i \le n$. The *Gram–Schmidt vectors* $b_1^*, \dots, b_n^*$ and the numbers $\mu_{i,j}$ are defined by

$$b_i^* = b_i - \sum_{j<i} \mu_{i,j} b_j^*, \qquad \mu_{i,j} = \frac{\langle b_i, b_j^*\rangle}{\langle b_j^*, b_j^*\rangle} \qquad (1 \le j < i \le n).$$

A basis $b_1, \dots, b_n$ of $L$ is *reduced* if

- $|\mu_{i,j}| \le \frac12$ for $1 \le j < i \le n$ (it is *size-reduced*), and
- $\|b_i^* + \mu_{i,i-1} b_{i-1}^*\|^2 \ge \frac34 \|b_{i-1}^*\|^2$ for $1 < i \le n$.

Write $\lambda_1(L)$ for the length of a shortest nonzero vector of $L$.

**The algorithm.** It keeps a current index $k$, starting at $k = 2$, and a basis of $L$ whose first $k-1$ vectors satisfy both conditions. It replaces $b_k$ by $b_k - r b_{k-1}$, with $r$ the integer nearest to $\mu_{k,k-1}$, so that $|\mu_{k,k-1}| \le \frac12$. If then $k > 2$ and $\|b_k^* + \mu_{k,k-1} b_{k-1}^*\|^2 < \frac34 \|b_{k-1}^*\|^2$, it interchanges $b_{k-1}$ and $b_k$ and replaces $k$ by $k-1$. Otherwise it repeats, as long as some $\mu_{k,l}$ with $l < k$ has $|\mu_{k,l}| > \frac12$, the replacement of $b_k$ by $b_k - r b_l$ for the largest such $l$ and the integer $r$ nearest to $\mu_{k,l}$, and then replaces $k$ by $k+1$. It stops when $k = n+1$.

**Theorem.** 1. The algorithm terminates, and its output is a reduced basis of $L$. It interchanges two basis vectors $O(n^2 \log B)$ times, and it performs $O(n^4 \log B)$ arithmetic operations (additions, subtractions, multiplications and divisions of integers) on integers of binary length $O(n \log B)$.

2. If $b_1, \dots, b_n$ is any reduced basis of a lattice $L \subseteq \mathbb{R}^n$, then for every nonzero $x \in L$

$$\|b_1\|^2 \le 2^{\,n-1} \|x\|^2, \qquad\text{so}\qquad \|b_1\| \le 2^{(n-1)/2}\,\lambda_1(L).$$

## Remarks

The source's claims beyond the statement above. Its constant $\tfrac34$ is not essential: "The constant $\tfrac34$ in (1.5) is arbitrarily chosen, and may be replaced by any fixed real number $y$ with $\tfrac14 < y < 1$", and "If $\tfrac34$ in (1.5) is replaced by $y$, with $\tfrac14 < y < 1$, then the powers of $2$ appearing in (1.7), (1.8) and (1.9) must be replaced by the same powers of $4/(4y-1)$" (Section 1, after (1.5) and (1.6)). For such a $y$, the argument of Proposition (1.11) then gives $\|b_1\|^2 \le \bigl(4/(4y-1)\bigr)^{n-1}\|x\|^2$ for every nonzero $x \in L$. The source also bounds the first vector of a reduced basis by the determinant, $\|b_1\| \le 2^{(n-1)/4}\, d(L)^{1/n}$ (1.9), and proves $\|b_j\|^2 \le 2^{n-1}\max\{\|x_1\|^2, \dots, \|x_t\|^2\}$ for $j \le t$ and linearly independent $x_1, \dots, x_t \in L$ (Proposition 1.12).

## Sources

- A. K. Lenstra, H. W. Lenstra Jr. and L. Lovász, "Factoring polynomials with rational coefficients", *Mathematische Annalen* 261(4):515–534, 1982, <https://doi.org/10.1007/BF01457454>: Section 1, equations (1.2)–(1.5) (reduced bases), Proposition (1.6) and Remark, Proposition (1.11), the algorithm (1.15)–(1.22), the termination argument (1.23) and Proposition (1.26).
