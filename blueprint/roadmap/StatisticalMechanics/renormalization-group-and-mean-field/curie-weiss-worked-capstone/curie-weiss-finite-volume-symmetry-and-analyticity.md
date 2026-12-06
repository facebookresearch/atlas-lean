# Finite-volume spin-flip symmetry and analyticity of the Curie–Weiss model

For every finite $N \ge 1$ and $\beta > 0$, global spin-flip symmetry forces $\mathbb{E}_{\beta,N}[m_N] = 0$, and the finite-volume pressure $\beta \mapsto p_N(\beta)$ is real-analytic on $(0, \infty)$, showing that non-analytic phase transitions require $N \to \infty$.

Let $N \ge 1$ be any finite integer and let $\mu_{\beta,N}$, $\widetilde{Z}_N(\beta)$, and $p_N(\beta) = N^{-1} \log \widetilde{Z}_N(\beta)$ be the zero-field Curie–Weiss Gibbs measure, normalized partition function, and finite-volume pressure at inverse temperature $\beta > 0$.

**Theorem (Finite-volume symmetry and real-analyticity).**

1. (Exact vanishing of finite-volume magnetization.) Define the global spin-flip bijection $T : \Omega_N \to \Omega_N$ by $(T\sigma)_i = -\sigma_i$. For every $\sigma \in \Omega_N$, $m_N(T\sigma) = -m_N(\sigma)$ and $H_N(T\sigma) = H_N(\sigma)$, so $\mu_{\beta,N}(T\sigma) = \mu_{\beta,N}(\sigma)$. Consequently, for every finite $N \ge 1$ and every $\beta > 0$,

$$
\mathbb{E}_{\beta,N}[m_N] = \sum_{\sigma \in \Omega_N} m_N(\sigma)\, \mu_{\beta,N}(\sigma) = 0,
$$

and more generally $\mathbb{E}_{\beta,N}[m_N^{2r+1}] = 0$ for every integer $r \ge 0$.

2. (Real-analyticity of the finite-volume partition function and pressure.) Grouping configurations by $k = |\{i : \sigma_i = +1\}| \in \{0, \dots, N\}$ with $m_k = (2k - N)/N$ gives the finite positive exponential sum

$$
\widetilde{Z}_N(\beta) = 2^{-N} \sum_{k=0}^{N} \binom{N}{k} \exp\Big(\frac{\beta N}{2}\, m_k^2\Big) > 0.
$$

Extending $\beta$ to $\mathbb{C}$ makes $\widetilde{Z}_N(z)$ an entire function that is strictly positive on $\mathbb{R}$, hence nonzero on an open neighborhood $U_N \subset \mathbb{C}$ of $\mathbb{R}$. Therefore $\beta \mapsto p_N(\beta) = N^{-1} \log \widetilde{Z}_N(\beta)$ is real-analytic on all of $\mathbb{R}$ (in particular on $(0, \infty)$), with no singularity at $\beta = 1$.

Consequently, neither non-analyticity of the pressure nor nonzero zero-field magnetization can occur at any finite $N$; both phenomena emerge strictly in the $N \to \infty$ thermodynamic limit.

## Depends on

- [Curie–Weiss Hamiltonian, partition function, and Gibbs measure](curie-weiss-hamiltonian-and-gibbs-measure.md): finite-volume Curie–Weiss Hamiltonian, partition function, and Gibbs measure

## Proof depends on

- [Curie–Weiss Hamiltonian, partition function, and Gibbs measure](curie-weiss-hamiltonian-and-gibbs-measure.md): exact invariance of $H_N$ under $\sigma \mapsto -\sigma$ and finite-sum form of $\widetilde{Z}_N(\beta)$

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, §2.1 and §3.2, [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
- R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Springer, 1985, Chapter IV, §IV.4, [doi:10.1007/978-1-4613-8533-2](https://doi.org/10.1007/978-1-4613-8533-2).
