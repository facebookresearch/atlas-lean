# Polynomial-time randomized algorithm for 1D gapped ground states (LVV)

A randomized classical algorithm finds an MPS approximation $|\Gamma\rangle$ ($|\langle \Omega | \Gamma \rangle| \ge 1 - \eta$) to the unique gapped ground state of a 1D nearest-neighbor Hamiltonian ($0 \le H_i \le I$, gap $\gamma > 0$, ground-state energy $\varepsilon_0$) with probability $\ge 1 - 1/\operatorname{poly}(n)$ in time $n^{c(d, \varepsilon_0, \gamma)}\operatorname{poly}(n/\eta)$, polynomial when $d$, $\gamma$ and $\varepsilon_0$ are constants.

Let $\mathcal{H} = (\mathbb{C}^d)^{\otimes n}$ ($n \ge 2$, $d \ge 2$) and let $H = \sum_{i=1}^{n-1} H_i$ be any nearest-neighbor local Hamiltonian with $0 \le H_i \le I$ having a unique ground state $|\Omega\rangle$ of energy $\varepsilon_0$, separated from excited states by spectral gap $\gamma > 0$ (frustration-freeness is not required).

(Landau–Vazirani–Vidick 2015, theorem in the Methods) For every accuracy parameter $\eta \in (0, 1)$, there exists a randomized classical algorithm running in time

$$
n^{c(d, \varepsilon_0, \gamma)} \cdot \operatorname{poly}\!\left(\frac{n}{\eta}\right),
$$

that with probability at least $1 - 1/\operatorname{poly}(n)$ outputs a matrix product state $|\Gamma\rangle$ of polynomial bond dimension satisfying $|\langle \Omega | \Gamma \rangle| \ge 1 - \eta$ (hence trace distance $\sqrt{1 - |\langle \Omega | \Gamma \rangle|^2} \le \sqrt{2\eta}$), where the exponent $c(d, \varepsilon_0, \gamma)$ depends on the local dimension, the gap and the ground-state energy, including a contribution of order $\varepsilon_0 / \gamma$. A constant gap and $0 \le H_i \le I$ alone do not bound $\varepsilon_0$ by a constant. Thus for fixed $d$, constant spectral gap $\gamma = \Omega(1)$ and constant ground-state energy $\varepsilon_0$, the 1D gapped ground-state problem is classically solvable in randomized polynomial time—contrasting with general 1D local Hamiltonians without a constant-gap promise, which are $\mathrm{QMA}$-complete (Aharonov–Gottesman–Irani–Kempe 2007).

## Expansion

This is a landmark algorithmic frontier theorem. A complete expansion adds pages for:

- **Viable-set dynamic programming sweep:** Maintain along sites $i = 1, \dots, n$ a small family $S_i$ of polynomial-bond-dimension MPS prefixes guaranteed to contain a state with inverse-polynomial overlap with the restriction of $|\Omega\rangle$ to $\{1, \dots, i\}$.
- **AGSP amplification and randomized bond-dimension trimming:** Apply a Chebyshev AGSP across the boundary cut to amplify overlap with $|\Omega\rangle$ while controlling bond dimension via randomized projection (dimension reduction) and convex-programming energy minimization inside the span of $S_i$.

## Depends on

- [Qudit local Hamiltonians, frustration-freeness and spectral gap](qudit-frustration-free-hamiltonian-and-spectral-gap.md)
- [Rényi area law implies efficient matrix product state approximation](area-law-implies-efficient-mps-approximation.md)

## Proof depends on

- [Hastings 1D area law for gapped local Hamiltonians](hastings-1d-area-law-for-gapped-hamiltonians.md)
- [Approximate ground-state projector (AGSP) entanglement bound](approximate-ground-state-projector-and-entanglement-reduction.md)
- [Rényi area law implies efficient matrix product state approximation](area-law-implies-efficient-mps-approximation.md)

## Sources

- Z. Landau, U. Vazirani and T. Vidick, *A polynomial time algorithm for the ground state of one-dimensional gapped local Hamiltonians*, Nature Physics 11 (2015), 566–569 (full version arXiv:1307.5143v1, Theorem 1). <https://doi.org/10.1038/nphys3345>
- D. Aharonov, D. Gottesman, S. Irani and J. Kempe, *The power of quantum systems on a line*, Proc. 48th Annual IEEE FOCS (2007), 373–383. <https://doi.org/10.1109/focs.2007.46>
