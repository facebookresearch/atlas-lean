# Grid cutoffs on the cube

For positive integers $d,N$, put $Q=[0,1]^d$ and $G_N=\{0,\ldots,N\}^d$. Define the flat-topped cutoff $\psi$ on the real line by

$$
\psi(t)=\begin{cases}
1 & |t|<1,\\
2-|t| & 1\le |t|\le 2,\\
0 & |t|>2.
\end{cases}
$$

For $m=(m_1,\ldots,m_d)\in G_N$, the grid cutoff centred at $m/N$ is the function on $Q$ given by

$$
\phi_m(x)=\prod_{j=1}^d\psi(3Nx_j-3m_j),\qquad x=(x_1,\ldots,x_d).
$$

## Sources

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*, [Neural Networks 94 (2017), 103–114](https://doi.org/10.1016/j.neunet.2017.07.002), read as [arXiv:1610.01145v3](https://arxiv.org/abs/1610.01145v3), §3.2, proof of Theorem 1, (5) and the definition below it, p. 10.
