# Worked four-spin binary Hopfield retrieval and exact Lyapunov energy descent

On an $N = 4$ zero-diagonal Hebbian Hopfield network storing a single pattern $\xi = (+1, +1, -1, -1)$, the patterns $\pm\xi$ are the exact global energy minimizers at $-3/2$, and corrupting bit $1$ produces local field $+3/4$ that restores $\xi$ in one asynchronous update.

**Theorem.** Fix $N = 4$, stored pattern $\xi = (+1, +1, -1, -1) \in \{-1, +1\}^4$, zero thresholds $\theta = 0$, and zero-diagonal Hebbian weights $W_{ij} = \frac{1}{4}\xi_i\xi_j$ for $i \ne j$ and $W_{ii} = 0$:

$$
W = \frac{1}{4}\begin{pmatrix} 0 & 1 & -1 & -1 \\ 1 & 0 & -1 & -1 \\ -1 & -1 & 0 & 1 \\ -1 & -1 & 1 & 0 \end{pmatrix}.
$$

1. *Exact energy and stability of $\xi$:* The Hopfield Lyapunov energy at $\xi$ is

    $$
    E(\xi) = -\frac{1}{2}\sum_{i \ne j} W_{ij}\xi_i\xi_j = -\frac{1}{2}\cdot\frac{1}{4}\cdot(4 \cdot 3) = -\frac{3}{2},
    $$

    and every site satisfies $h_i(\xi)\xi_i = \frac{3}{4} > 0$, so $\xi$ and its mirror $-\xi$ are the unique global energy minimizers on $\{-1, +1\}^4$.

2. *One-step error correction:* Flipping bit $1$ gives the corrupted state $\tilde{s} = (-1, +1, -1, -1)$ with energy $E(\tilde{s}) = 0$ and local field at site $1$

    $$
    h_1(\tilde{s}) = W_{12}\tilde{s}_2 + W_{13}\tilde{s}_3 + W_{14}\tilde{s}_4 = \frac{1}{4}(+1) + \Bigl(-\frac{1}{4}\Bigr)(-1) + \Bigl(-\frac{1}{4}\Bigr)(-1) = +\frac{3}{4} > 0.
    $$

    A single asynchronous update at site $1$ sets $s_1 \leftarrow \operatorname{sgn}(h_1(\tilde{s})) = +1$, restoring $\xi$ immediately with exact energy decrease $\Delta E = -3/2 = -2|h_1(\tilde{s})| < 0$.

**Derivation.** For every $s \in \{-1, +1\}^4$, writing the overlap $m(s) = \frac{1}{4}\sum_{i=1}^4 \xi_i s_i$ (taking values in $\{\pm 1, \pm 1/2, 0\}$) gives the closed identity $E(s) = -2 m(s)^2 + \frac{1}{2}$ (since $\sum_{i \ne j} \xi_i\xi_j s_i s_j = (\sum_i \xi_i s_i)^2 - 4$). Hence $E(\xi) = -2(1)^2 + \frac{1}{2} = -\frac{3}{2}$ and $E(\tilde{s}) = -2(\frac{1}{2})^2 + \frac{1}{2} = 0$, matching direct coordinate evaluation and the asynchronous descent formula.

## Depends on

- [Binary Hopfield associative memory network and Lyapunov energy](binary-hopfield-network-and-energy.md)
- [Monotone energy descent and finite-time convergence of asynchronous Hopfield updates](hopfield-asynchronous-lyapunov-descent.md)

## Proof depends on

- [Binary Hopfield associative memory network and Lyapunov energy](binary-hopfield-network-and-energy.md)
- [Monotone energy descent and finite-time convergence of asynchronous Hopfield updates](hopfield-asynchronous-lyapunov-descent.md)

## Sources

- J. J. Hopfield, "Neural networks and physical systems with emergent collective computational abilities," *Proceedings of the National Academy of Sciences* 79(8) (1982), 2554–2558. <https://doi.org/10.1073/pnas.79.8.2554>
- J. Hertz, A. Krogh, and R. G. Palmer, *Introduction to the Theory of Neural Computation*, Addison-Wesley, 1991 (CRC Press reissue, 2018), Ch. 2, §2.1–2.2. <https://doi.org/10.1201/9780429499661>
