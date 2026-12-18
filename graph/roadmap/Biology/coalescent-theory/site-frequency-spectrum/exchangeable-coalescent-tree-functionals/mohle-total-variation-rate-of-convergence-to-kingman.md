# Mohle's total-variation rate of convergence of Cannings genealogies to Kingman's coalescent

For exchangeable Cannings models, the time-scaled ancestral partitions of a sample are within $C(c_N + (d_N + e_N)/c_N)$ of Kingman's coalescent in total variation, which is of order $N^{-1}$ for Wright-Fisher and $N^{-2}$ for Moran.

Let $n \ge 2$, $N \ge \max(n,4)$, and consider a haploid Cannings model of constant size $N$ with exchangeable offspring numbers $(\nu_1,\dots,\nu_N)$, writing $(x)_k = x(x-1)\cdots(x-k+1)$. Let $c_N = \mathbb E[(\nu_1)_2]/(N-1) \gt 0$ be the probability that two given lineages share a parent, $d_N = \mathbb E[(\nu_1)_3]/((N-1)(N-2))$ the probability that three given lineages share a parent, and $e_N = \mathbb E[(\nu_1)_2(\nu_2)_2]/((N-2)(N-3))$ the probability that two given disjoint pairs merge into two distinct parents. Let $R^{(N)}_r$ be the ancestral partition of a sample of size $n$ after $r$ generations and $\Pi^{(n)}$ Kingman's $n$-coalescent.

**Theorem (Möhle, 2000).** For $k \ge 1$ and $0 \lt t_1 \lt \dots \lt t_k$ there is a constant $C = C(n, k, t_k)$, depending on the number $k$ of observation times, such that

$$
d_{\mathrm{TV}}\Bigl(\mathcal L\bigl(R^{(N)}_{\lfloor t_1/c_N\rfloor},\dots,R^{(N)}_{\lfloor t_k/c_N\rfloor}\bigr),\ \mathcal L\bigl(\Pi^{(n)}_{t_1},\dots,\Pi^{(n)}_{t_k}\bigr)\Bigr) \le C\Bigl(c_N + \frac{d_N + e_N}{c_N}\Bigr).
$$

The bound depends, up to constants, only on the factorial moments $\mathbb E[(\nu_1)_2]$, $\mathbb E[(\nu_1)_3]$ and $\mathbb E[(\nu_1)_2(\nu_2)_2]$; it tends to zero when $c_N \to 0$ and $d_N/c_N \to 0$. For the Wright-Fisher model $c_N = 1/N$ and $d_N, e_N$ are of order $N^{-2}$, giving a rate of order $N^{-1}$; for the Moran model $d_N = e_N = 0$ and $c_N = 2/(N(N-1))$, giving $N^{-2}$. For one time point the bound is uniform on compact intervals, $\sup_{0 \le t \le T}d_{\mathrm{TV}}\bigl(\mathcal L(R^{(N)}_{\lfloor t/c_N\rfloor}), \mathcal L(\Pi^{(n)}_t)\bigr) \le C(n,T)\bigl(c_N + (d_N + e_N)/c_N\bigr)$. No bound uniform in the number of observation times holds: observations at $jc_N$ and $(j + \tfrac12)c_N$ fall in the same generation, between which the discrete chain cannot move.

## Depends on

- [Cannings model of a haploid population](../../multiple-merger-coalescents/cannings-models/cannings-model.md)
- [Finite-dimensional distributions of Kingman's coalescent](../../multiple-merger-coalescents/kingman-limit-of-cannings-models/kingman-fdd.md)

## Proof depends on

- [Double-merger bound of a Cannings model](../../multiple-merger-coalescents/kingman-limit-of-cannings-models/double-bound.md)
- [Möhle–Sagitov: genealogies converge to Kingman's in finite dimensions](../../multiple-merger-coalescents/kingman-limit-of-cannings-models/tendsto-chain-fdd.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Cannings models, the one-generation transition matrix of the ancestral partition chain, and the quantities $c_N$, $d_N$, $e_N$.
2. Expansion of the one-step matrix as $I + c_NQ + O(c_N^2 + d_N + e_N)$, with $Q$ Kingman's generator, controlling triple and double mergers by inclusion-exclusion.
3. Telescoping of $\lfloor t/c_N\rfloor$ products of stochastic matrices against $e^{tQ}$, and the examples of the Wright-Fisher and Moran models.

## Sources

- [Möhle, *Total variation distances and rates of convergence for ancestral coalescent processes in exchangeable population models*, Advances in Applied Probability (2000)](https://doi.org/10.1239/aap/1013540343)
