# Quantum walk marked-element detection and quadratic hitting-time speedup

Given $T$ at least the square root of the hitting time to every allowed nonempty marked set, the Szegedy walk detects whether $M \ne \emptyset$ with $O(T)$ walk steps.

Let $P$ be an ergodic reversible Markov chain on a finite state space $X$ with stationary distribution $\pi$ ($\pi(x) P_{xy} = \pi(y) P_{yx}$), let $M \subsetneq X$ be a subset of marked states promised to be either empty or to satisfy $\pi(M) \ge \varepsilon > 0$ (with $M \neq \emptyset$ in (2)), and let $P'$ be the absorbing chain obtained by replacing rows $x \in M$ with $P'_{xy} = \delta_{xy}$. Let $\mathrm{HT}(P, M)$ denote the expected classical hitting time to reach $M$ starting from $\pi$.

(Szegedy 2004, Theorem 1 for ergodic symmetric chains; Magniez–Nayak–Richter–Santha 2012, Theorem 1 for general ergodic reversible chains) Starting from the stationary superposition $|\pi\rangle = \sum_{x \in X} \sqrt{\pi(x)} |x\rangle |p_x\rangle$, running phase estimation on the modified Szegedy walk operator $W_{P'}$ distinguishes $M = \emptyset$ from $M \neq \emptyset$ with constant success probability using

$$
O\!\left(\sqrt{\mathrm{HT}(P, M)}\right)
$$

calls to $W_{P'}$ and its inverse (a quadratic speedup over classical hitting time $\mathrm{HT}(P, M)$).

## Proof sketch

For (1), when $M = \emptyset$, $|\pi\rangle$ is a $+1$-eigenstate of $W_P$; when $M \neq \emptyset$, the discriminant matrix $D(P')$ has eigenvalues $\cos\theta_j$ on the unmarked subspace whose inverse-gap sum satisfies $\sum_j |\langle \pi | v_j \rangle|^2 / (1 - \cos\theta_j) = \mathrm{HT}(P, M)$, so the effective phase gap of $W_{P'}$ seen by $|\pi\rangle$ scales as $\Omega(1/\sqrt{\mathrm{HT}(P, M)})$, which quantum phase estimation detects in $O(\sqrt{\mathrm{HT}(P, M)})$ calls.

## Depends on

- [Szegedy discriminant spectral mapping theorem](szegedy-spectral-mapping-theorem.md)
- [Amplitude amplification](../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)
- [Quantum phase estimation](../../../ComputerScience/quantum-algorithms/quantum-phase-estimation.md)

## Proof depends on

- [Szegedy discriminant spectral mapping theorem](szegedy-spectral-mapping-theorem.md)
- [Quantum phase estimation](../../../ComputerScience/quantum-algorithms/quantum-phase-estimation.md)

## Sources

- M. Szegedy, *Quantum speed-up of Markov chain based algorithms*, Proc. 45th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2004), 32–41, Theorem 1. <https://doi.org/10.1109/FOCS.2004.53>
- F. Magniez, A. Nayak, P. C. Richter and M. Santha, *On the hitting times of quantum versus random walks*, Algorithmica 63 (2012), 91–116, Theorem 3.6 (numbered as in arXiv:0808.0084). <https://doi.org/10.1007/s00453-011-9521-6>
