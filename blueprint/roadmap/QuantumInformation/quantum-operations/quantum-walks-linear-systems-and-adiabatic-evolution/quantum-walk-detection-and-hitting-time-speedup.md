# Quantum walk marked-element detection and quadratic hitting-time speedup

Given $T$ at least the quantum $\varepsilon$-error hitting time of a marked state $z$, the Szegedy walk detects whether $z$ is marked with $O(\log(1/\varepsilon)\, T)$ walk steps; for a reversible chain with positive eigenvalues that hitting time is the square root of the classical $\varepsilon$-error hitting time.

Let $P$ be an ergodic reversible Markov chain on a finite state space $X$ with stationary distribution $\pi$ ($\pi(x) P_{xy} = \pi(y) P_{yx}$), let $z \in X$, and let $0 < \varepsilon < 1$. Let $\mathrm{QHT}_\varepsilon(P, z)$ be the quantum $\varepsilon$-error $z$-hitting time of $P$ and $\mathrm{HT}_\varepsilon(P, z)$ the classical $\varepsilon$-error hitting time of $z$ from $\pi$ (Magniez–Nayak–Richter–Santha, §3.2 and §2, in the numbering of arXiv:0808.0084).

1. (Magniez–Nayak–Richter–Santha 2012, Theorem 3.6 and Corollary 3.7.) For every $T \ge \max\{1, \mathrm{QHT}_\varepsilon(P, z)\}$, the detection procedure run with precision $1/T$ on the stationary superposition $|\pi\rangle = \sum_{x \in X} \sqrt{\pi(x)}\, |x\rangle |p_x\rangle$ accepts with probability $1 - O(\varepsilon)$ when $z$ is marked and with probability $0$ when no state is marked, and uses $O(\log(1/\varepsilon) \cdot T)$ applications of the controlled walk operator.

2. (Magniez–Nayak–Richter–Santha 2012, §3.4.) If the eigenvalues of $P$ are all positive (which the lazy chain $\gamma P + (1 - \gamma) I$, $\gamma < 1/2$, ensures), then $\mathrm{QHT}_\varepsilon(P, z) = \sqrt{\mathrm{HT}_\varepsilon(P, z)}$.

## Proof sketch

Item 1 follows from phase estimation applied to the walk operator with $z$ marked, whose phases near $0$ are controlled by the spectral data that define $\mathrm{QHT}_\varepsilon$. For item 2, write the stationary vector restricted to $X \setminus \{z\}$ in the eigenbasis of $P$ with row and column $z$ removed: its eigenvalues $\cos \theta_j$ give walk phases $\pm \theta_j$, and the quantum hitting-time variable is the square root of the classical one.

## Depends on

- [Szegedy discriminant spectral mapping theorem](szegedy-spectral-mapping-theorem.md)
- [Amplitude amplification](../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)
- [Quantum phase estimation](../../../ComputerScience/quantum-algorithms/quantum-phase-estimation.md)

## Proof depends on

- [Szegedy discriminant spectral mapping theorem](szegedy-spectral-mapping-theorem.md)
- [Quantum phase estimation](../../../ComputerScience/quantum-algorithms/quantum-phase-estimation.md)

## Sources

- M. Szegedy, *Quantum speed-up of Markov chain based algorithms*, Proc. 45th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2004), 32–41, Theorem 1. <https://doi.org/10.1109/FOCS.2004.53>
- F. Magniez, A. Nayak, P. C. Richter and M. Santha, *On the hitting times of quantum versus random walks*, Algorithmica 63 (2012), 91–116, Theorem 3.6, Corollary 3.7 and §3.4 (numbered as in arXiv:0808.0084). <https://doi.org/10.1007/s00453-011-9521-6>
