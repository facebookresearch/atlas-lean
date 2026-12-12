# Coleman Extremal Theorem for Antisymmetrized Geminal Powers

For even $N$ and $M$, the antisymmetrized geminal power built from a geminal with equal weights on $M/2$ orbital pairs has largest two-particle matrix eigenvalue exactly $N(M-N+2)/M$, so it saturates the Yang-Sasaki bound.

Let $M \ge N \ge 2$ be even integers, write $N = 2n$ and $M = 2m$, and let $a_1, \dots, a_M$ be annihilation operators on the fermionic Fock space over $\mathbb{C}^M$ obeying the canonical anticommutation relations. Define the equal-weight pair creation operator and the antisymmetrized geminal power (AGP) state

$$
b^{\dagger} = \sum_{p=1}^{m} a_{2p-1}^{\dagger} a_{2p}^{\dagger}, \qquad \Phi = \frac{(b^{\dagger})^{n} |0\rangle}{\lVert (b^{\dagger})^{n} |0\rangle \rVert} \in \bigwedge\nolimits^N \mathbb{C}^M,
$$

where $|0\rangle$ is the vacuum. Let $D$ be the two-particle matrix of $\Phi$, $D_{ij;kl} = \langle \Phi, a_i^{\dagger} a_j^{\dagger} a_l a_k \Phi \rangle$, normalized to trace $N(N-1)$, and let $w \in \mathbb{C}^{M^2}$ be the unit vector with $w_{2p-1,2p} = -w_{2p,2p-1} = (2m)^{-1/2}$ for $1 \le p \le m$ and all other entries zero. Then:

(a) $\langle w, D w \rangle = \frac{2}{m} \langle \Phi, b^{\dagger} b \Phi \rangle = \frac{2 n (m - n + 1)}{m} = \frac{N(M-N+2)}{M}$;

(b) consequently $\lambda_{\max}(D) = N(M-N+2)/M$ with eigenvector $w$, so the upper bound $N(M-N+2)/M$ on the largest eigenvalue of two-particle matrices of N-fermion states on $\mathbb{C}^M$ is attained;

(c) for fixed even $N$, $N(M-N+2)/M \to N$ as $M \to \infty$; in the normalization of trace $N(N-1)/2$ over unordered pairs, the extremal eigenvalue is $N(M-N+2)/(2M)$, which tends to $N/2$.

## Context

Coleman identified antisymmetrized geminal powers with an equal-weight extreme geminal as the fermion states of maximal pair condensation, the finite-basis model of the BCS condensate. The theorem shows that the Yang-Sasaki bound is sharp for even particle numbers.

## Depends on

- [Yang-Sasaki Bound on Two-Fermion Density Matrix Eigenvalues](yang-sasaki-2rdm-eigenvalue-bound.md)

## Proof depends on

- [Yang-Sasaki Bound on Two-Fermion Density Matrix Eigenvalues](yang-sasaki-2rdm-eigenvalue-bound.md)

## Expansion

With $C = \sum_{k,l} w_{kl} a_l a_k$ one has $\langle w, D w \rangle = \langle \Phi, C^{\dagger} C \Phi \rangle$, and a direct computation gives $C = \sqrt{2/m}\, b$. The operators $S_+ = b^{\dagger}$, $S_- = b$ and $S_z = \frac{1}{2}(\hat{N} - m)$ satisfy $[S_+, S_-] = 2 S_z$ on the span of states with each orbital pair empty or doubly occupied; the vacuum is a lowest-weight vector of quasi-spin $m/2$, and $\Phi$ has $S_z = n - m/2$, so $\langle \Phi, S_+ S_- \Phi \rangle = \frac{m}{2}(\frac{m}{2}+1) - (n - \frac{m}{2})^2 + (n - \frac{m}{2}) = n(m-n+1)$. This gives (a); (b) follows since $\lambda_{\max}(D) \ge \langle w, D w \rangle$ and the Yang-Sasaki bound gives the reverse inequality, and (c) is arithmetic. Prerequisites are the CAR algebra with pair operators, the finite-dimensional su(2) lowest-weight computation, and the Rayleigh quotient characterization of $\lambda_{\max}$.

## Sources

- [A. J. Coleman, Structure of fermion density matrices, Rev. Mod. Phys. 35 (1963) 668-686](https://doi.org/10.1103/RevModPhys.35.668)
