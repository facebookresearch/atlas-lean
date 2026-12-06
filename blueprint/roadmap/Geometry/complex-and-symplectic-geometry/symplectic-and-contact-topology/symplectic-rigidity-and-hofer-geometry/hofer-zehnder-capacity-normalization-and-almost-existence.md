# Hofer–Zehnder normalization and almost-existence of closed characteristics

The Hofer–Zehnder capacity is a normalized symplectic capacity, and finiteness of the Hofer–Zehnder capacity on an ambient symplectic manifold guarantees closed characteristics on a dense set of regular energy levels of a proper Hamiltonian.

Let $n \ge 1$.

1. **Normalization:** For every $r > 0$,

    $$
    c_{\mathrm{HZ}}(B^{2n}(r), \omega_0) = c_{\mathrm{HZ}}(Z^{2n}(r), \omega_0) = \pi r^2,
    $$

    so $c_{\mathrm{HZ}}$ is a normalized symplectic capacity. The lower bound $c_{\mathrm{HZ}}(B^{2n}(r)) \ge \pi r^2$ comes from explicit radial slow Hamiltonians $H(z) = f(|z|^2)$ with $0 \le f' < \pi$, while the upper bound $c_{\mathrm{HZ}}(Z^{2n}(r)) \le \pi r^2$ is proved variationally using the symplectic action functional on loop space.

2. **Almost-existence theorem:** Let $(M, \omega)$ be a symplectic manifold with $c_{\mathrm{HZ}}(M, \omega) < \infty$, and let $H : M \to \mathbb R$ be a smooth proper function with compact regular levels $H^{-1}(c)$ for all $c$ in an open interval $I = (a, b)$. Then the set of $c \in I$ for which the regular hypersurface $H^{-1}(c)$ carries at least one closed characteristic (periodic orbit of $X_H$) is dense in $I$.

## Depends on

- [Hofer–Zehnder capacity](hofer-zehnder-capacity.md)

## Proof depends on

- [Hofer–Zehnder capacity](hofer-zehnder-capacity.md)
- [Gromov's non-squeezing theorem](gromov-non-squeezing-theorem.md)

## Expansion

An expansion into self-contained steps separates:

- **Explicit radial slow Hamiltonians on $B^{2n}(r)$:** verifying $c_{\mathrm{HZ}}(B^{2n}(r)) \ge \pi r^2$;
- **Variational minimax on $H^{1/2}(S^1, \mathbb R^{2n})$:** proving that every smooth Hamiltonian supported in $Z^{2n}(r)$ with maximum strictly greater than $\pi r^2$ admits a nonconstant periodic orbit of period $T \in (0, 1]$, establishing $c_{\mathrm{HZ}}(Z^{2n}(r)) \le \pi r^2$ (Hofer–Zehnder, Chapter 3);
- **Levels near a compact regular level:** for a compact regular level with a neighbourhood of finite capacity, a periodic orbit on each level of a sequence converging to it, hence a dense set of levels (Hofer–Zehnder, Chapter 4, Theorem 1 and its Corollary).

## Sources

- H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994, [doi:10.1007/978-3-0348-8540-9](https://doi.org/10.1007/978-3-0348-8540-9), Chapter 3, Theorem 4 (Normalization on $B^{2n}$ and $Z^{2n}$) and Chapter 4, Theorem 1 and its Corollary (almost-existence of periodic orbits).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §12.4–12.5 (the Hofer–Zehnder capacity; a variational argument).
