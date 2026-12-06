# Exact infinite-volume pressure of the Curie–Weiss model

For every $\beta > 0$, the infinite-volume Curie–Weiss pressure exists and equals the exact one-dimensional variational supremum $p(\beta) = \sup_{m \in [-1,1]} (\frac{\beta m^2}{2} - I(m))$.

Let $\beta > 0$, let $\widetilde{Z}_N(\beta) = 2^{-N} Z_N(\beta)$ be the normalized zero-field Curie–Weiss partition function on $\{-1, +1\}^N$, let $p_N(\beta) = N^{-1} \log \widetilde{Z}_N(\beta)$, and let $I(m) = \frac{1+m}{2}\log(1+m) + \frac{1-m}{2}\log(1-m)$ on $[-1, 1]$ (with $0\log 0 = 0$).

**Theorem.** For every $\beta > 0$, the infinite-volume normalized pressure exists and satisfies

$$
p(\beta) := \lim_{N \to \infty} \frac{1}{N} \log\big(2^{-N} Z_N(\beta)\big) = \sup_{m \in [-1, 1]} \Big(\frac{\beta m^2}{2} - I(m)\Big) = \sup_{y \in \mathbb{R}} \Big(\log\cosh(\beta y) - \frac{\beta y^2}{2}\Big).
$$

Equivalently, in counting-measure normalization, $\lim_{N \to \infty} N^{-1} \log Z_N(\beta) = \log 2 + p(\beta)$, specializing the general Curie–Weiss free energy $f(\beta, h)$ at $J = 1, h = 0$ via $p(\beta) = -\beta f(\beta, 0) - \log 2$ (with $I(m)$ shifted by $+\log 2$ relative to the counting-measure entropy functional).

**Derivation via Stirling/Laplace shell bounds.** Grouping configurations by $k = |\{i : \sigma_i = +1\}|$ with $m_k = (2k - N)/N$ writes

$$
\widetilde{Z}_N(\beta) = \sum_{k=0}^{N} 2^{-N} \binom{N}{k} e^{\frac{\beta N}{2} m_k^2}.
$$

Applying the two-sided shell bounds $\frac{1}{N+1} e^{-N I(m_k)} \le 2^{-N}\binom{N}{k} \le e^{-N I(m_k)}$ yields, for every $N \ge 1$,

$$
\max_{0 \le k \le N} \Phi_\beta(m_k) - \frac{\log(N + 1)}{N} \le p_N(\beta) \le \max_{0 \le k \le N} \Phi_\beta(m_k) + \frac{\log(N + 1)}{N},
$$

where $\Phi_\beta(m) = \frac{\beta m^2}{2} - I(m)$. Because $\Phi_\beta$ is continuous on $[-1, 1]$ and the grid $\{m_k\}_{k=0}^N$ has mesh $2/N \to 0$, the discrete maximum converges to $\sup_{[-1, 1]} \Phi_\beta$ while $\frac{\log(N+1)}{N} \to 0$. The same limit also follows independently by applying Laplace's method to the Hubbard–Stratonovich integral.

## Depends on

- [Curie–Weiss Hamiltonian, partition function, and Gibbs measure](curie-weiss-hamiltonian-and-gibbs-measure.md): normalized finite-volume Curie–Weiss pressure $p_N(\beta)$
- [Binary Cramér rate function and magnetization-shell bounds](binary-cramer-rate-function-and-shell-bounds.md): rate function $I(m)$ and two-sided binomial shell bounds
- [Hubbard–Stratonovich Gaussian representation of the Curie–Weiss model](curie-weiss-hubbard-stratonovich-representation.md): Hubbard–Stratonovich dual variational formula
- [Curie–Weiss mean-field magnet](../../spin-models/curie-weiss-mean-field-magnet.md): general $(J, h)$ Curie–Weiss free energy specialized here to $J = 1, h = 0$ with normalized pressure $p = -\beta f - \log 2$

## Proof depends on

- [Binary Cramér rate function and magnetization-shell bounds](binary-cramer-rate-function-and-shell-bounds.md): explicit finite-$N$ upper and lower bounds on $2^{-N}\binom{N}{k}$
- [Hubbard–Stratonovich Gaussian representation of the Curie–Weiss model](curie-weiss-hubbard-stratonovich-representation.md): equivalence with $\sup_y (\log\cosh(\beta y) - \frac{\beta y^2}{2})$
- [Curie–Weiss mean-field magnet](../../spin-models/curie-weiss-mean-field-magnet.md): normalization conversion $p(\beta) = -\beta f(\beta, 0) - \log 2$

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 2, Proposition 2.5 and Eq. (2.6), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
- R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Springer, 1985, Chapter IV, Theorem IV.4.1, [doi:10.1007/978-1-4613-8533-2](https://doi.org/10.1007/978-1-4613-8533-2).
