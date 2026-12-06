# Magniez–Nayak–Roland–Santha quantum walk search

For an ergodic reversible Markov chain with eigenvalue gap $\delta$ and marked fraction at least $\varepsilon$, the MNRS walk determines whether a marked element exists, and finds one if so, at cost $O(\mathsf{S} + \varepsilon^{-1/2}(\delta^{-1/2}\mathsf{U} + \mathsf{C}))$.

Let $P$ be an ergodic reversible Markov chain on a finite state space $X$ with stationary distribution $\pi$ ($\pi(x) P_{xy} = \pi(y) P_{yx}$), let $M \subsetneq X$ be a subset of marked states promised to be either empty or to satisfy $\pi(M) \ge \varepsilon > 0$.

(Magniez–Nayak–Roland–Santha 2011, Theorem 3, numbered as in arXiv:quant-ph/0608026) If the unmarked ergodic reversible chain $P$ has absolute spectral gap $\delta = 1 - \max_{j \ge 2} |\lambda_j(P)| > 0$ and setup, update, and checking costs $\mathsf{S}, \mathsf{U}, \mathsf{C}$, the MNRS quantum walk algorithm, with high probability, determines whether $M$ is empty or finds an element of $M$, at total cost

$$
O\!\left(\mathsf{S} + \frac{1}{\sqrt{\varepsilon}}\left(\frac{1}{\sqrt{\delta}}\, \mathsf{U} + \mathsf{C}\right)\right),
$$

generalizing Grover's $O(1/\sqrt{\varepsilon})$ speedup (the complete graph where $\delta = 1$) to arbitrary Markov chains.

## Proof sketch

The spectral mapping of $W_P$ guarantees eigenphase gap $\Delta(W_P) = 2\arccos(1 - \delta) \ge 2\sqrt{\delta}$, so $O(1/\sqrt{\delta})$ walk steps implement an approximate reflection about $|\pi\rangle$ via phase estimation, and $O(1/\sqrt{\varepsilon})$ outer Grover iterations rotate $|\pi\rangle$ into the marked subspace.

## Depends on

- [Quantum walk detection of a marked state within the quantum hitting time](quantum-walk-detection-and-hitting-time-speedup.md)
- [Phase gap of the Szegedy walk](szegedy-walk-phase-gap.md)

## Proof depends on

- [Phase gap of the Szegedy walk](szegedy-walk-phase-gap.md)

## Sources

- F. Magniez, A. Nayak, J. Roland and M. Santha, *Search via quantum walk*, SIAM J. Comput. 40 (2011), 142–164, Theorem 3 (numbered as in arXiv:quant-ph/0608026). <https://doi.org/10.1137/090745854>
