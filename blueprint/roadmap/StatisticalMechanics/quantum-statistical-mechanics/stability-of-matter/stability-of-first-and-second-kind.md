# Stability of matter of the first and second kind

Stability of the first kind requires the ground-state energy $E_0(N,K;R)$ to be bounded below for fixed $N$ and $K$, while stability of the second kind requires a linear lower bound $E_0(N,K;R) \ge -C(N+K)$ uniform in $N, K$ and nuclear coordinates.

Let $H_{N,K}(R)$ be the many-body Coulomb Hamiltonian for $N \ge 1$ mobile fermions (electrons with $q$ spin states) and $K \ge 1$ static nuclei at pairwise distinct locations $R = (R_1, \dots, R_K) \in (\mathbb{R}^3)^K$ with charges $0 < Z_j \le Z$, and let $E_0(N, K; R)$ be its ground-state energy on $\bigwedge^N L^2(\mathbb{R}^3; \mathbb{C}^q)$.

1. **Stability of the first kind.** The system is *stable of the first kind* if for every fixed $N \ge 1$ and $K \ge 1$, the infimum over distinct nuclear configurations is finite:

$$
\inf_{\substack{R \in (\mathbb{R}^3)^K \\ R_j \neq R_k}} E_0(N, K; R) > -\infty.
$$

(In three dimensions, the uncertainty principle / Hardy inequality guarantees stability of the first kind.)

2. **Stability of the second kind (thermodynamic stability).** The system is *stable of the second kind* if there exists a constant $C = C(q, Z) \in [0, \infty)$, independent of $N$, $K$, and the nuclear configuration $R$, such that for all $N \ge 1$, $K \ge 1$, and all distinct nuclear configurations $R \in (\mathbb{R}^3)^K$,

$$
E_0(N, K; R) \ge -C\,(N + K).
$$

Stability of the second kind is the quantum analogue of Ruelle's classical stability condition and is required to prevent gravitational-like collapse and to establish existence of the thermodynamic limit of the free energy per particle for Coulomb matter.

## Depends on

- [Many-body non-relativistic Coulomb Hamiltonian](many-body-coulomb-hamiltonian.md): many-body Coulomb Hamiltonian $H_{N,K}(R)$ and ground-state energy $E_0(N, K; R)$

## Proof depends on

- [Many-body non-relativistic Coulomb Hamiltonian](many-body-coulomb-hamiltonian.md): ground-state energy definition

## Sources

- E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2010, Chapter 2 (Stability of the First Kind) and Chapter 3, Definition 3.1 (Stability of the Second Kind), [doi:10.1017/CBO9780511819681](https://doi.org/10.1017/CBO9780511819681).
- E. H. Lieb, "The stability of matter", *Reviews of Modern Physics* 48 (1976), 553–569, §I, [doi:10.1103/RevModPhys.48.553](https://doi.org/10.1103/RevModPhys.48.553).
