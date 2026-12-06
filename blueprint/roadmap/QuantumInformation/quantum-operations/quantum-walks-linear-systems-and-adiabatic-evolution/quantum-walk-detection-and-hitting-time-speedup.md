# Quantum walk marked-element detection and quadratic hitting-time speedup

For an ergodic reversible Markov chain $P$ with stationary distribution $\pi$ and hitting time $\mathrm{HT}(P, M)$, the Szegedy walk detects whether $M \neq \emptyset$ in $O(\sqrt{\mathrm{HT}(P, M)})$ steps, and the MNRS walk finds a marked vertex at cost $O(\mathsf{S} + \varepsilon^{-1/2}(\delta^{-1/2}\mathsf{U} + \mathsf{C}))$.

Let $P$ be an ergodic reversible Markov chain on a finite state space $X$ with stationary distribution $\pi$ ($\pi(x) P_{xy} = \pi(y) P_{yx}$), let $M \subsetneq X$ be a subset of marked states promised to be either empty or to satisfy $\pi(M) \ge \varepsilon > 0$ (with $M \neq \emptyset$ in (2)), and let $P'$ be the absorbing chain obtained by replacing rows $x \in M$ with $P'_{xy} = \delta_{xy}$. Let $\mathrm{HT}(P, M)$ denote the expected classical hitting time to reach $M$ starting from $\pi$.

**(1) Quadratic hitting-time speedup for detection.** (Szegedy 2004, Theorem 1 for ergodic symmetric chains; Magniez–Nayak–Richter–Santha 2012, Theorem 1 for general ergodic reversible chains) Starting from the stationary superposition $|\pi\rangle = \sum_{x \in X} \sqrt{\pi(x)} |x\rangle |p_x\rangle$, running phase estimation on the modified Szegedy walk operator $W_{P'}$ distinguishes $M = \emptyset$ from $M \neq \emptyset$ with constant success probability using

$$
O\!\left(\sqrt{\mathrm{HT}(P, M)}\right)
$$

calls to $W_{P'}$ and its inverse (a quadratic speedup over classical hitting time $\mathrm{HT}(P, M)$).

**(2) MNRS spatial search in terms of spectral gap $\delta$ and $\varepsilon$.** (Magniez–Nayak–Roland–Santha 2011, Theorem 1) If the unmarked ergodic reversible chain $P$ has absolute spectral gap $\delta = 1 - \max_{j \ge 2} |\lambda_j(P)| > 0$ and setup, update, and checking costs $\mathsf{S}, \mathsf{U}, \mathsf{C}$, the MNRS quantum walk algorithm finds a marked vertex $x \in M$ with high probability at total cost

$$
O\!\left(\mathsf{S} + \frac{1}{\sqrt{\varepsilon}}\left(\frac{1}{\sqrt{\delta}}\, \mathsf{U} + \mathsf{C}\right)\right),
$$

generalizing Grover's $O(1/\sqrt{\varepsilon})$ speedup (the complete graph where $\delta = 1$) to arbitrary Markov chains.

## Proof sketch

For (1), when $M = \emptyset$, $|\pi\rangle$ is a $+1$-eigenstate of $W_P$; when $M \neq \emptyset$, the discriminant matrix $D(P')$ has eigenvalues $\cos\theta_j$ on the unmarked subspace whose inverse-gap sum satisfies $\sum_j |\langle \pi | v_j \rangle|^2 / (1 - \cos\theta_j) = \mathrm{HT}(P, M)$, so the effective phase gap of $W_{P'}$ seen by $|\pi\rangle$ scales as $\Omega(1/\sqrt{\mathrm{HT}(P, M)})$, which quantum phase estimation detects in $O(\sqrt{\mathrm{HT}(P, M)})$ calls. For (2), the spectral mapping of $W_P$ guarantees eigenphase gap $\Delta(W_P) = 2\arccos(1 - \delta) \ge 2\sqrt{\delta}$, so $O(1/\sqrt{\delta})$ walk steps implement an approximate reflection about $|\pi\rangle$ via phase estimation, and $O(1/\sqrt{\varepsilon})$ outer Grover iterations rotate $|\pi\rangle$ into the marked subspace.

## Depends on

- [Szegedy discriminant spectral mapping theorem](szegedy-spectral-mapping-theorem.md)
- [Amplitude amplification](../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)
- [Quantum phase estimation](../../../ComputerScience/quantum-algorithms/quantum-phase-estimation.md)

## Proof depends on

- [Szegedy discriminant spectral mapping theorem](szegedy-spectral-mapping-theorem.md)
- [Quantum phase estimation](../../../ComputerScience/quantum-algorithms/quantum-phase-estimation.md)

## Sources

- M. Szegedy, *Quantum speed-up of Markov chain based algorithms*, Proc. 45th Annual IEEE FOCS (2004), 32–41, Theorem 1. <https://doi.org/10.1109/FOCS.2004.53>
- F. Magniez, A. Nayak, J. Roland and M. Santha, *Search via quantum walk*, SIAM J. Comput. 40 (2011), 142–164, Theorem 1. <https://doi.org/10.1137/090745854>
- F. Magniez, A. Nayak, P. C. Richter and M. Santha, *On the hitting times of quantum versus random walks*, Algorithmica 63 (2012), 91–116, Theorem 1. <https://doi.org/10.1007/s00453-011-9521-6>
