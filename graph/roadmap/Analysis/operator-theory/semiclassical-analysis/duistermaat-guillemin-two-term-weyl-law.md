# Duistermaat–Guillemin refinement of Weyl's law under non-periodicity

On a compact smooth $n$-dimensional Riemannian manifold $(M, g)$ without boundary ($n \ge 2$) whose periodic unit-speed geodesics form a set of Liouville measure zero in $S^*M$, the Duistermaat–Guillemin theorem sharpens Hörmander's $O(\lambda^{(n-1)/2})$ Weyl remainder to $o(\lambda^{(n-1)/2})$.

**Theorem (Duistermaat–Guillemin).** Let $(M, g)$ be a closed smooth Riemannian manifold of dimension $n \ge 2$. Assume that the set of points $(x, \xi) \in S^*M$ lying on a periodic geodesic has Liouville measure zero. Then the eigenvalue counting function $N(\lambda)$ of $-\Delta_g$ satisfies

$$
N(\lambda) = \frac{\omega_n \operatorname{Vol}_g(M)}{(2\pi)^n} \lambda^{n/2} + o\!\left(\lambda^{(n-1)/2}\right) \qquad \text{as } \lambda \to +\infty.
$$

More generally, for any positive self-adjoint elliptic $P \in \Psi^1_{\mathrm{cl}}(M)$ with vanishing subprincipal symbol whose periodic bicharacteristics of $p_1 = \sigma_1(P)$ have Liouville measure zero in $S^*M$, the counting function $N_P(\lambda) = \#\{j : \mu_j \le \lambda\}$ satisfies

$$
N_P(\lambda) = (2\pi)^{-n} \operatorname{Vol}_{T^*M}(\{p_1 \le 1\}) \lambda^n + o(\lambda^{n-1}) \qquad \text{as } \lambda \to +\infty.
$$

## Expansion

A good expansion contains:

1. **Half-wave propagator as a global FIO:** construction of $U(t) = e^{-it\sqrt{-\Delta_g}}$ in $I^{-1/4}(\mathbb{R} \times M, M; C_{\mathrm{geo}})$ for all $t \in \mathbb{R}$.
2. **Duistermaat–Guillemin wave trace formula:** Poisson relation confining $\operatorname{sing\,supp}(\operatorname{Tr} U(t))$ to $\{0\}$ and the lengths $\pm L(\gamma)$ of periodic geodesics, plus computation of the singularity at $t = 0$ (whose subleading $t$-coefficient vanishes when the subprincipal symbol is zero).
3. **Long-time Tauberian theorem:** deducing $N(\lambda) - c_0 \lambda^{n/2} = o(\lambda^{(n-1)/2})$ from smallness of the smoothed wave trace on $[-T, T] \setminus \{0\}$ for arbitrarily large $T > 0$ via the measure-zero periodicity hypothesis.

## Depends on

- [Weyl's eigenvalue counting law with sharp Hörmander remainder](sharp-weyl-eigenvalue-counting-law.md)
- [Global principal symbol calculus, Maslov bundle, and clean FIO composition](../fourier-integral-operators/global-fio-principal-symbol-and-maslov-bundle.md)

## Proof depends on

- [Weyl's eigenvalue counting law with sharp Hörmander remainder](sharp-weyl-eigenvalue-counting-law.md)
- [Global principal symbol calculus, Maslov bundle, and clean FIO composition](../fourier-integral-operators/global-fio-principal-symbol-and-maslov-bundle.md)
- [Semiclassical Egorov theorem](semiclassical-egorov-theorem.md)

## Sources

- Johannes J. Duistermaat and Victor W. Guillemin, "The spectrum of positive elliptic operators and periodic bicharacteristics", *Inventiones Mathematicae* **29** (1975), 39–79, Theorem 3.5 and Corollary 3.6, [DOI: 10.1007/bf01405172](https://doi.org/10.1007/bf01405172).
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Section 29.3, [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
