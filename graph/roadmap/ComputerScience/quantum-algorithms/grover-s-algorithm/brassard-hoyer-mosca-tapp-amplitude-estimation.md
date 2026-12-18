# Brassard–Høyer–Mosca–Tapp: quantum amplitude estimation

Combining amplitude amplification with phase estimation, Brassard, Høyer, Mosca and Tapp estimate the success probability $a$ of a quantum algorithm to additive error of order $\sqrt{a(1-a)}/M + 1/M^2$ using $M$ evaluations of the success predicate, quadratically fewer than classical sampling needs.

**Theorem (Brassard–Høyer–Mosca–Tapp, 2002).** Let $\mathcal{A}$ be a unitary (a quantum algorithm without measurements) on a finite-dimensional space with computational basis $\{|x\rangle\}$, let $\chi$ be a Boolean function on the basis labels, let $\Pi$ be the projector onto the span of the $|x\rangle$ with $\chi(x) = 1$, and let $a = \|\Pi \mathcal{A}|0\rangle\|^2 \in [0, 1]$. Let $S_\chi$ multiply $|x\rangle$ by $-1$ when $\chi(x) = 1$, let $S_0$ multiply $|0\rangle$ by $-1$ and fix the other basis states, and let $Q = -\mathcal{A} S_0 \mathcal{A}^{-1} S_\chi$. For an integer $M \ge 1$, the algorithm $\mathrm{Est\_Amp}(\mathcal{A}, \chi, M)$ prepares $|0\rangle_M \otimes \mathcal{A}|0\rangle$, applies the quantum Fourier transform $F_M$ on $\mathbb{Z}_M$ to the first register, applies $\Lambda_M(Q) : |j\rangle|y\rangle \mapsto |j\rangle Q^j |y\rangle$ ($0 \le j < M$), applies $F_M^{-1}$, measures the first register with outcome $y \in \{0, \dots, M-1\}$, and outputs $\tilde a = \sin^2(\pi y / M) \in [0, 1]$. It uses $M$ evaluations of $\chi$ in the source's accounting (equivalently $O(M)$ applications of $\mathcal{A}$ and $\mathcal{A}^{-1}$), and for every integer $k \ge 1$

$$
|\tilde a - a| \le 2\pi k \frac{\sqrt{a(1-a)}}{M} + k^2 \frac{\pi^2}{M^2}
$$

holds with probability at least $8/\pi^2$ when $k = 1$ and with probability greater than $1 - \frac{1}{2(k-1)}$ when $k \ge 2$. Moreover, if $a = 0$ then $\tilde a = 0$ with certainty, and if $a = 1$ and $M$ is even then $\tilde a = 1$ with certainty.

## Expansion

For $0 < a < 1$, write $\mathcal{A}|0\rangle = |\Psi_1\rangle + |\Psi_0\rangle$ with $|\Psi_1\rangle = \Pi \mathcal{A}|0\rangle$; both components are nonzero and span a two-dimensional $Q$-invariant subspace on which $Q$ is a rotation by $2\theta_a$, where $\sin^2 \theta_a = a$ and $0 < \theta_a < \pi/2$. Hence $\mathcal{A}|0\rangle$ is an equal-weight superposition of eigenvectors $|\Psi_\pm\rangle$ with eigenvalues $e^{\pm 2 i \theta_a}$; after $\Lambda_M(Q)$ and $F_M^{-1}$, the outcome distribution is the phase-estimation distribution for $\theta_a/\pi$ or for $1 - \theta_a/\pi$, which give the same value of $\sin^2(\pi y/M)$. The error distribution of the Fourier estimate (the source's Theorem 11) together with the estimate $|\sin^2 \tilde\theta - \sin^2 \theta| \le 2 |\tilde\theta - \theta| \sqrt{a(1-a)} + (\tilde\theta - \theta)^2$ (the source's Lemma 7) gives the bound. The endpoints need a separate direct argument, because the good or the bad component then vanishes and the span above is one-dimensional. If $a = 0$, then $S_\chi \mathcal{A}|0\rangle = \mathcal{A}|0\rangle$ and $S_0 |0\rangle = -|0\rangle$, so $Q \mathcal{A}|0\rangle = \mathcal{A}|0\rangle$; every controlled power acts trivially, $F_M^{-1} F_M |0\rangle = |0\rangle$, and $y = 0$, $\tilde a = 0$ with certainty. If $a = 1$, then $Q \mathcal{A}|0\rangle = -\mathcal{A}|0\rangle$, so the first register becomes $M^{-1/2} \sum_j (-1)^j |j\rangle = F_M |M/2\rangle$ when $M$ is even, hence $y = M/2$ and $\tilde a = \sin^2(\pi/2) = 1$ with certainty.

Key unstated prerequisites needed before this node is ready for formalization:

- The two-dimensional invariant subspace of $Q$ when $0 < a < 1$, and the direct eigenvector computation at $a \in \{0, 1\}$.
- The outcome distribution of phase estimation with the Fourier transform on $\mathbb{Z}_M$ (the source's Theorem 11), including the bound $8/\pi^2$ for the two nearest outcomes.
- The angle-to-amplitude error propagation for $\sin^2$ (the source's Lemma 7).
- The source's convention for counting evaluations of $\chi$ inside $\Lambda_M(Q)$.

## Depends on

- [Amplitude amplification](../amplitude-amplification.md)
- [Quantum phase estimation](../quantum-phase-estimation.md)

## Proof depends on

- [Amplitude amplification](../amplitude-amplification.md)
- [Quantum phase estimation](../quantum-phase-estimation.md)

## Sources

- G. Brassard, P. Høyer, M. Mosca and A. Tapp, “Quantum amplitude amplification and estimation”, *Contemporary Mathematics* 305 (2002), 53–74, [doi:10.1090/conm/305/05215](https://doi.org/10.1090/conm/305/05215) (Section 4: algorithm Est_Amp and Theorem 12 (Amplitude Estimation), with Theorem 11 and Lemma 7).
