# Kannai continuity properties of the core

Kannai showed that the core is upper hemicontinuous in the data of a market: limits of core allocations of converging markets are core allocations of the limit market, so atomless markets approximate cores of large finite markets.

**Setting.** An atomless exchange economy has a complete atomless probability space of traders $(T,\mathcal{T},\mu)$, $\ell$ commodities, an integrable endowment $\omega:T\to\mathbb{R}^{\ell}_{+}$ with $\int_T\omega\,d\mu\gg 0$, and for each $t$ a complete, transitive, continuous preference $\succsim_t$ on $\mathbb{R}^{\ell}_{+}$ that is strongly monotone ($y\ge x$, $y\neq x$ imply $y\succ_t x$) and measurable in $t$. An allocation is an integrable $x:T\to\mathbb{R}^{\ell}_{+}$ with $\int_T x\,d\mu=\int_T\omega\,d\mu$. A coalition $S\in\mathcal{T}$ with $\mu(S)>0$ blocks $x$ if some integrable $y$ on $S$ has $\int_S y\,d\mu=\int_S\omega\,d\mu$ and $y(t)\succ_t x(t)$ for almost every $t\in S$. An allocation is competitive if for some $p\in\mathbb{R}^{\ell}_{+}\setminus\{0\}$ and almost every $t$, $x(t)$ is $\succsim_t$-maximal in $\{z\in\mathbb{R}^{\ell}_{+}:p\cdot z\le p\cdot\omega(t)\}$.

**Convergence of markets.** A sequence of markets $\mathcal{E}_k$ on the same trader space, with endowments $\omega_k$ and preferences $\succsim_{t}^{k}$ satisfying the same assumptions, converges to $\mathcal{E}$ if $\omega_k\to\omega$ in $L^1(\mu)$ and, for almost every $t$, $\succsim_t^{k}\to\succsim_t$ in the topology of closed convergence of graphs in $\mathbb{R}^{\ell}_{+}\times\mathbb{R}^{\ell}_{+}$.

**Theorem (Kannai 1970).** If $\mathcal{E}_k\to\mathcal{E}$, $x_k$ is in the core of $\mathcal{E}_k$ for each $k$, and $x_k\to x$ in $L^1(\mu)$, then $x$ is in the core of $\mathcal{E}$. Equivalently, the core correspondence has closed graph:

$$
\big(\mathcal{E}_k\to\mathcal{E},\ x_k\in\operatorname{Core}(\mathcal{E}_k),\ x_k\to x\big)\ \Longrightarrow\ x\in\operatorname{Core}(\mathcal{E}).
$$

The core is not lower hemicontinuous in general: core allocations of the limit need not be limits of core allocations.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Suppose a coalition $S$ blocks $x$ in $\mathcal{E}$ via $y$; use continuity and strong monotonicity to make the improvement robust, with a strictly positive resource surplus.
- Use closed convergence of preferences and $L^1$ convergence of $x_k$, $\omega_k$ (with Egorov's theorem) to find a slightly smaller coalition on which $y$ remains strictly preferred to $x_k$ for large $k$.
- Redistribute the surplus to restore exact feasibility in $\mathcal{E}_k$, contradicting $x_k$ in the core.

## Sources

- [Kannai (1970), Continuity Properties of the Core of a Market, Econometrica 38, 791-815](https://doi.org/10.2307/1909693)
