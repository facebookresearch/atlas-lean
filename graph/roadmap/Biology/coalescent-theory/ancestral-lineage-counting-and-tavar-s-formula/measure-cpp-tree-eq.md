# The coalescent point process of i.i.d. branch lengths, stopped at depth `T`

Let $P$ be a measure on a measurable space $\Omega$. Let $(H_i)_{i \in \mathbb{N}}$ be a
family of measurable maps to the extended naturals $\mathbb{N} \cup \{\infty\}$, independent
with respect to $P$. Suppose $F : \mathbb{N} \to \mathbb{R}$ is
nonnegative and $P(H_i > n) = F(n)$ for every $i,n \in \mathbb{N}$, where $F(n)$ is viewed as an
extended nonnegative real.

For a natural depth $T$ and any finite list $x_1,\ldots,x_m$ of integers in $[1,T]$, the
measure of the event that $H_i = x_i$ for $1 \le i \le m$ and $H_{m+1} > T$ is

$$
F(T) \prod_{i=1}^{m} \bigl(F(x_i-1)-F(x_i)\bigr).
$$

This event gives the node depths $[T,x_1,\ldots,x_m]$ when the process stops at the first
index $i \ge 1$ with $H_i > T$. The list may be empty, in which case the product is $1$.
