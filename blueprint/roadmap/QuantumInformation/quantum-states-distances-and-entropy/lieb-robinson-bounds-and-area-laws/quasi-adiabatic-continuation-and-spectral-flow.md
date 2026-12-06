# Quasi-adiabatic continuation and spectral flow for gapped phases

Along any smooth path of local Hamiltonians $H(s)$ ($s \in [0, 1]$) with a uniform spectral gap $\gamma > 0$, there exists an explicit quasi-local Hermitian generator $D(s)$ whose unitary evolution $U(s)$ transports the initial ground-state projector $P_0(0)$ exactly to the final projector $P_0(s)$ (equivalently, the automorphism $\alpha_s(A) = U(s)^\dagger A U(s)$ maps $P_0(s)$ to $P_0(0)$) while preserving locality via a Lieb–Robinson bound, proving automorphic equivalence of gapped quantum phases.

Let $(\Lambda, d)$ be a finite quantum lattice spin system and let $H(s) = \sum_{Z \subseteq \Lambda} \Phi_Z(s)$ ($s \in [0, 1]$) be a $C^1$ path of local Hamiltonians with uniformly bounded interaction norms $\sup_{s \in [0,1]} \|\Phi(s)\|_\mu < \infty$ and $\sup_{s \in [0,1]} \|\Phi'(s)\|_\mu < \infty$ ($\mu > 0$). Suppose the ground-state projector $P_0(s)$ of $H(s)$ is separated from the rest of the spectrum by a uniform spectral gap $\gamma > 0$ for all $s \in [0, 1]$.

(Hastings–Wen 2005; Bachmann–Michalakis–Nachtergaele–Sims 2012, Theorem 4.5) Let $W_\gamma \in L^1(\mathbb{R})$ be an odd, real-valued, sub-exponentially decaying filter function whose Fourier transform satisfies $\widehat{W}_\gamma(\omega) = -i / \omega$ for all $|\omega| \ge \gamma$ (with $|W_\gamma(t)|$ decaying faster than any power of $|t|$). Define the Hermitian *quasi-adiabatic generator*

$$
D(s) = \int_{-\infty}^{\infty} W_\gamma(t)\, e^{i t H(s)} H'(s) e^{-i t H(s)}\, dt,
$$

and let $U(s)$ be the unitary family solving $-i \frac{d}{ds} U(s) = D(s) U(s)$ with $U(0) = I$. Then:

**(1) Exact spectral flow.** For every $s \in [0, 1]$, $U(s) P_0(0) U(s)^\dagger = P_0(s)$.

**(2) Quasi-locality.** $D(s)$ decomposes into a sum of quasi-local terms $D(s) = \sum_{Z} \Psi_Z(s)$ with sub-exponential spatial decay governed by $v_{\mathrm{LR}} / \gamma$, uniformly in $|\Lambda|$, so the automorphism $\alpha_s(A) = U(s)^\dagger A U(s)$ obeys a sub-exponential Lieb–Robinson bound.

## Proof sketch

Differentiating $P_0(s)$ in the eigenbasis of $H(s)$ gives $P_0'(s) = i[D(s), P_0(s)]$ whenever $\langle E_j | D(s) | E_k \rangle = \frac{i}{E_j - E_k} \langle E_j | H'(s) | E_k \rangle$ for $E_j \in \sigma_0(s)$, $E_k \notin \sigma_0(s)$. Since $|E_j - E_k| \ge \gamma$, the Fourier condition $\widehat{W}_\gamma(\omega) = -i/\omega$ on $|\omega| \ge \gamma$ enforces this identity exactly, proving Part 1. For Part 2, localize each Heisenberg-evolved term $e^{itH(s)}\Phi_Z'(s)e^{-itH(s)}$ to balls $B_\ell(Z)$ using the light-cone approximation bound and integrate against the fast-decaying weight $W_\gamma(t)$.

## Depends on

- [Light-cone approximation of Heisenberg time evolution](light-cone-approximation-of-heisenberg-evolution.md)

## Proof depends on

- [Light-cone approximation of Heisenberg time evolution](light-cone-approximation-of-heisenberg-evolution.md)

## Sources

- M. B. Hastings and X.-G. Wen, *Quasiadiabatic continuation of quantum states: the stability of topological ground-state degeneracy and emergent gauge invariance*, Phys. Rev. B 72 (2005), 045141, Section II. <https://doi.org/10.1103/PhysRevB.72.045141>
- S. Bachmann, S. Michalakis, B. Nachtergaele and R. Sims, *Automorphic equivalence within gapped phases of quantum lattice systems*, Commun. Math. Phys. 309 (2012), 835–871, Lemma 2.3 and Theorem 4.5. <https://doi.org/10.1007/s00220-011-1380-0>
