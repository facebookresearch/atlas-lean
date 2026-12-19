# Identifiability of directed paths with endpoint inputs, outputs, and leaks

**Theorem (Meshkat and Shiu, §5, Table 2, directed-path row, p. 6).** Let the compartment graph be $1\to 2\to\cdots\to n$ with $n\ge 2$. The input set is $\{1\}$, the output set is $\{n\}$, and the leak set is exactly $\{1,n\}$. Write $b_k=a_{k+1,k}$ for the unknown constant rate on the edge $k\to k+1$ for $1\le k<n$. The parameter vector is $(b_1,\ldots,b_{n-1},a_{01},a_{0n})$, where $a_{01}$ and $a_{0n}$ are the endpoint leak rates. All interior leak rates are zero. For compartment states $x_k(t)$, the equations, with time arguments suppressed, are

$$
\begin{aligned}
\dot x_1 &= u_1-(b_1+a_{01})x_1,\\
\dot x_k &= b_{k-1}x_{k-1}-b_kx_k && (2\le k<n),\\
\dot x_n &= b_{n-1}x_{n-1}-a_{0n}x_n,\\
y_n &= x_n.
\end{aligned}
$$

Thus the sole input $u_1(t)$ enters with coefficient one and the sole output is the state at $n$. For generic rates, a generic input function $u_1(t)$, and a generic initial state $x(0)$ that is not supplied separately, only finitely many parameter vectors are compatible with the noiseless input and output measurements. The model is therefore generically locally structurally identifiable.

## Sources

- N. Meshkat and A. Shiu, “Structural identifiability of compartmental models: recent progress and future directions,” *Current Opinion in Systems Biology* (2025), arXiv:2507.04496v1. Model and data conventions: §2.1 and Example 2.1, Eq. (2) (p. 2), and §2.2 (pp. 2–3). Result: §5, Table 2, directed-path row (p. 6), citing Bortner and Meshkat [7], Proposition 3.29. <https://arxiv.org/abs/2507.04496>
