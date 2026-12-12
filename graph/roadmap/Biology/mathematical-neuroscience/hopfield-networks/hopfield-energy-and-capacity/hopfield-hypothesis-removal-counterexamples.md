# Hypothesis-removal counterexamples for finite binary Hopfield networks

Dropping weight symmetry, permitting nonzero self-couplings, or overloading an $N = 4$ binary Hopfield network with $p = 3$ patterns each break monotone energy descent, error correction, or pattern stability via explicit limit cycles and spurious states.

**Theorem.** On binary Hopfield networks with $\theta = 0$, removing any of the three core retrieval hypotheses yields an explicit finite counterexample:

1. *Dropping weight symmetry ($W_{ij} \ne W_{ji}$):* At $N = 4$, take $W_{12} = -\frac{1}{2}$, $W_{21} = +\frac{1}{4}$, $W_{34} = W_{43} = \frac{1}{4}$, and all other entries $0$. Starting from $(+1, +1, +1, +1)$ and updating sites in the fair round-robin order $1, 2, 3, 4$ (sites $3$ and $4$ have $h_3 s_3 = h_4 s_4 = +\frac{1}{4} > 0$ and never flip) yields the strict $4$-cycle

    $$
    (+,+,+,+) \xrightarrow{i=1} (-,+,+,+) \xrightarrow{i=2} (-,-,+,+) \xrightarrow{i=1} (+,-,+,+) \xrightarrow{i=2} (+,+,+,+),
    $$

    along which $E(s)$ oscillates between $-1/8$ and $-3/8$, strictly *increasing* by $+1/4$ on every site-$2$ flip.

2. *Nonzero self-couplings ($W_{ii} \ne 0$):* Take the $N = 4$ single-pattern off-diagonal weights $W_{ij} = \frac{1}{4}\xi_i\xi_j$ ($i \ne j$) for $\xi = (+1, +1, -1, -1)$. With negative self-couplings $W_{ii} = -1$, site $1$ at $\xi$ has $h_1(\xi) = -1(+1) + \frac{3}{4} = -\frac{1}{4} < 0$, flipping $\xi$ to $\tilde{s} = (-1, +1, -1, -1)$ with energy increase $\Delta E = E(\tilde{s}) - E(\xi) = +\frac{3}{2} > 0$, after which $h_1(\tilde{s}) = +\frac{7}{4} > 0$ flips back to $\xi$ in a strict $2$-cycle. With overly large positive self-couplings $W_{ii} = +1$, monotone descent persists but $h_1(\tilde{s}) = +1(-1) + \frac{3}{4} = -\frac{1}{4} < 0$, trapping the corrupted state $\tilde{s}$ as a spurious fixed point.

3. *Overloading ($p = 3$ patterns at $N = 4$, and odd mixtures):* For three non-orthogonal patterns $\xi^{(1)} = (+1,+1,-1,-1)$, $\xi^{(2)} = (+1,+1,+1,-1)$, and $\xi^{(3)} = (+1,-1,-1,-1)$ with $W_{ii} = 0$, pattern stability breaks: $h_3(\xi^{(2)})\xi_3^{(2)} = -\frac{1}{4} < 0$ and $h_2(\xi^{(3)})\xi_2^{(3)} = -\frac{1}{4} < 0$. Moreover, with three mutually orthogonal patterns $\xi^{(1)} = (+1,+1,-1,-1)$, $\xi^{(2)} = (+1,+1,+1,+1)$, $\xi^{(3)} = (+1,-1,+1,-1)$ and raw outer-product self-couplings $W_{ii} = 3/4$, the majority-vote mixture $m = \operatorname{sgn}(\xi^{(1)} + \xi^{(2)} + \xi^{(3)})$ equals $(+1,+1,+1,-1) \notin \{\pm\xi^{(\mu)}\}$ and is a strict spurious fixed point with $h_i(m)m_i \in \{\frac{1}{2}, \frac{3}{2}\} > 0$. With $W_{ii} = 0$, exhaustive enumeration of all $\binom{8}{3} = 56$ distinct $p = 3$ triples at $N = 4$ shows no triple admits a strict zero-diagonal spurious $3$-mixture; for three orthogonal patterns, the zero-diagonal field $\frac{1}{2} - \frac{3}{N}$ first becomes positive for $N > 6$, and at $N = 8$ three orthogonal Hadamard patterns yield a strict zero-diagonal spurious $3$-mixture with $h_i(m)m_i \in \{\frac{1}{8}, \frac{9}{8}\} > 0$.

**Derivation.** Every example follows by direct rational arithmetic on local fields $h_i(s) = \sum_j W_{ij} s_j$ and energies $E(s) = -\frac{1}{2}\sum_{i,j} W_{ij} s_i s_j$ from the settled Hopfield definitions.

## Depends on

- [Worked four-spin binary Hopfield retrieval and exact Lyapunov energy descent](hopfield-four-spin-worked-retrieval-capstone.md)
- [Monotone energy descent and finite-time convergence of asynchronous Hopfield updates](hopfield-asynchronous-lyapunov-descent.md)

## Proof depends on

- [Worked four-spin binary Hopfield retrieval and exact Lyapunov energy descent](hopfield-four-spin-worked-retrieval-capstone.md)
- [Monotone energy descent and finite-time convergence of asynchronous Hopfield updates](hopfield-asynchronous-lyapunov-descent.md)

## Sources

- J. J. Hopfield, "Neural networks and physical systems with emergent collective computational abilities," *Proceedings of the National Academy of Sciences* 79(8) (1982), 2554–2558. <https://doi.org/10.1073/pnas.79.8.2554>
- D. J. Amit, H. Gutfreund, and H. Sompolinsky, "Spin-glass models of neural networks," *Physical Review A* 32(2) (1985), 1007–1018. <https://doi.org/10.1103/PhysRevA.32.1007>
- J. Bruck, "On the convergence properties of the Hopfield model," *Proceedings of the IEEE* 78(10) (1990), 1579–1585. <https://doi.org/10.1109/5.58341>
