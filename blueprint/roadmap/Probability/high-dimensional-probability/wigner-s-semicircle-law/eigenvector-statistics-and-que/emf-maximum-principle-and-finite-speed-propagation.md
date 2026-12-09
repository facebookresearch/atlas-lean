# Maximum principle and finite-speed relaxation of the eigenvector moment flow

Using an $\ell^\infty$ maximum principle and finite speed of propagation, the eigenvector moment flow $f_t(\boldsymbol{\eta})$ relaxes to $1$ globally at rate $C N^{n\omega + \varepsilon - 2\delta}$ on time scale $t = N^{-1/4+\delta}$, and in the bulk at time scale $t = N^{-1+\varepsilon}$ with error $C N^{-c}$.

Fix $N \ge 2$, $\beta \in \{1, 2\}$, a fixed particle count $n \ge 1$, and a deterministic real unit vector $\mathbf{q} \in \mathbb{R}^N$. Let $H(t)$ evolve by matrix Dyson Brownian motion from an initial matrix $H(0)$. For $\omega > \xi > 0$ let $A_1(\mathbf{q}, \omega, \xi, N)$ be the event that for all $t \in [0, 1]$ and all $z = E + i\eta$ with $|E| \le \omega^{-1}$ and $N^{-1+\omega} \le \eta \le \omega^{-1}$, the resolvent $G(z) = (H(t) - z)^{-1}$ satisfies $|\langle \mathbf{q}, G(z)\mathbf{q}\rangle - m(z)| < N^{\xi}\bigl(\sqrt{\operatorname{Im} m(z)/(N\eta)} + 1/(N\eta)\bigr)$ and $|N^{-1}\operatorname{tr} G(z) - m(z)| < N^{\xi}/(N\eta)$, where $m$ is the Stieltjes transform of the semicircle law (Bourgade–Yau, equations (4.1) and (4.4)), and let $A(\mathbf{q}, \omega, \xi, \nu, N)$ be the set of pairs $(H(0), \boldsymbol{\lambda})$ of initial matrix and eigenvalue path for which $A_1(\mathbf{q}, \omega, \xi, N)$ has conditional probability greater than $1 - N^{-\nu}$ (Bourgade–Yau, equation (4.7)), and let $f_t(\boldsymbol{\eta})$ be the associated eigenvector moment flow on $\Omega_n$.

1. **Global relaxation via maximum principle (Bourgade–Yau, Section 4, Theorem 4.3):** Let $t = N^{-1/4 + \delta}$ with $\delta \in (n\omega/2, 1/4]$, $\omega > \xi > 0$, and $n\omega < 1/2$. If $H(0)$ is a generalized Wigner matrix and $(H(0), \boldsymbol{\lambda}) \in A(\mathbf{q}, \omega, \xi, \nu, N)$ for some $\nu > 2$, then for every $\varepsilon > 0$ and all sufficiently large $N$,

    $$
    \sup_{\boldsymbol{\eta} \in \Omega_n} \bigl|f_t(\boldsymbol{\eta}) - 1\bigr| \le C N^{n\omega + \varepsilon - 2\delta},
    $$

    where $C$ depends on $\varepsilon, \omega, \delta, n$ and not on $\mathbf{q}$.

2. **Optimal-time bulk relaxation via finite speed of propagation (Bourgade–Yau, Section 7, Theorem 7.4):** Fix arbitrarily small $\alpha, \varepsilon > 0$ and set $t = N^{-1 + \varepsilon}$. There exists $\omega_0 > 0$ such that, whenever the path $(H(s))_{0 \le s \le 1}$ lies in $A_1(\mathbf{q}, \omega, \xi, N)$ for some $0 < \xi < \omega < \omega_0$ and the finite speed of propagation estimate of Bourgade–Yau, equation (7.17), holds, there exists $c > 0$ such that for all sufficiently large $N$,

    $$
    \sup_{\boldsymbol{\eta} \in \Omega_n,\; \boldsymbol{\eta} \subset \llbracket \alpha N, (1 - \alpha) N \rrbracket} \bigl|f_t(\boldsymbol{\eta}) - 1\bigr| \le C N^{-c}.
    $$

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Duality and reversibility of the eigenvector moment flow](eigenvector-moment-flow-duality-and-reversibility.md)

## Proof depends on

- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)
- [Isotropic eigenvector delocalization for generalized Wigner matrices](isotropic-eigenvector-delocalization.md)
- [Duality and reversibility of the eigenvector moment flow](eigenvector-moment-flow-duality-and-reversibility.md)

## Expansion

Decompose the EMF relaxation proof into three stages following Bourgade–Yau (2017), Sections 4, 6, and 7:

1. **Local spectral averaging from isotropic local law:** prove that for any $n$-particle configuration $\boldsymbol{\eta}$, the local average $\operatorname{Av}_\eta(f_t)$ over eigenvalues within window $\eta \gg N^{-1}$ is $1 + O(N^{-c})$ by expressing resolvent traces of $\langle \mathbf{q}, \operatorname{Im} G(z) \mathbf{q}\rangle$ in terms of $f_t$.
2. **Parabolic maximum principle:** evaluate $\partial_t f_t = \mathcal{B}(t) f_t$ at an extremal configuration $\boldsymbol{\eta}_*$ where $f_t$ achieves its maximum, splitting jumps into short-range ($|i - j| \le \ell$) and long-range terms to derive a quantitative contraction ODE for $\max_{\boldsymbol{\eta}} (f_t(\boldsymbol{\eta}) - 1)$ at time $t = N^{-1/4+\delta}$ (Theorem 4.3).
3. **Finite speed of propagation and bulk localization:** establish the finite-speed estimate (Section 6, Lemma 6.2) and flattened short-range dynamics (Section 7, Lemma 7.3) to localize the maximum principle in the bulk at optimal time $t = N^{-1+\varepsilon}$ (Theorem 7.4).

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6), Section 4, Theorem 4.3, Section 6, Lemma 6.2, and Section 7, Lemma 7.3 and Theorem 7.4.
