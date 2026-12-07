# Dovbysh–Sudakov representation of weakly exchangeable overlap arrays

Every weakly exchangeable infinite random positive-semidefinite symmetric array $(R_{\ell,\ell'})_{\ell,\ell'\ge 1}$ is representable as inner products $\langle \sigma^\ell, \sigma^{\ell'}\rangle + a_\ell \delta_{\ell,\ell'}$ of conditionally i.i.d. draws from a random Hilbert-space measure.

Let $R = (R_{\ell, \ell'})_{\ell, \ell' \ge 1}$ be a random infinite symmetric real matrix such that:

- for every $n \ge 1$, the $n \times n$ principal submatrix $(R_{\ell, \ell'})_{1 \le \ell, \ell' \le n}$ is almost surely positive semidefinite;
- $R$ is *weakly exchangeable*: for every finite permutation $\pi$ of $\mathbb{N}$, $(R_{\pi(\ell), \pi(\ell')})_{\ell, \ell' \ge 1} \stackrel{d}{=} (R_{\ell, \ell'})_{\ell, \ell' \ge 1}$.

**Theorem (Dovbysh–Sudakov, 1982; Panchenko, 2010, Theorem 1; Panchenko, 2013, Theorem 1.7).** Let $H$ be a separable real Hilbert space. There exists a random probability measure $\mu$ on $H \times [0, \infty)$ such that the infinite array $R$ has the exact distributional representation

$$
\bigl(R_{\ell, \ell'}\bigr)_{\ell, \ell' \ge 1} \;\stackrel{d}{=}\; \Bigl(\langle \sigma^\ell, \sigma^{\ell'} \rangle_H + a_\ell\, \delta_{\ell, \ell'}\Bigr)_{\ell, \ell' \ge 1},
$$

where, conditionally on $\mu$, the pairs $(\sigma^\ell, a_\ell)_{\ell \ge 1}$ are i.i.d. draws from $\mu$.

In particular, when $R$ is a subsequential limit of spin-glass overlap arrays with $R_{\ell, \ell} = 1$ almost surely, the random measure $\mu$ is supported on the closed unit ball of $H$ with $a_\ell = 1 - \|\sigma^\ell\|_H^2 \ge 0$, representing the asymptotic Gibbs measure as a random measure on Hilbert space whose pure states are encoded by $\sigma^\ell$ (with the diagonal excess $a_\ell$ capturing intra-state self-overlap $1 - q_{\mathrm{EA}}$).

## Depends on

- [de Finetti's theorem for exchangeable sequences in a standard Borel space](../../../Probability/foundations/exchangeable-sequences/de-finetti-theorem-for-exchangeable-sequences-in.md): de Finetti representation of exchangeable sequences in standard Borel spaces

## Proof depends on

- [de Finetti's theorem for exchangeable sequences in a standard Borel space](../../../Probability/foundations/exchangeable-sequences/de-finetti-theorem-for-exchangeable-sequences-in.md): Aldous–Hoover / de Finetti factorization applied to conditionally exchangeable arrays

## Sources

- D. Panchenko, "On the Dovbysh–Sudakov representation result", *Electronic Communications in Probability* 15 (2010), 330–338, Theorem 1, [doi:10.1214/ECP.v15-1562](https://doi.org/10.1214/ECP.v15-1562).
- D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer Monographs in Mathematics, Springer, 2013, Chapter 1, Theorem 1.7, [doi:10.1007/978-1-4614-6289-7](https://doi.org/10.1007/978-1-4614-6289-7).
