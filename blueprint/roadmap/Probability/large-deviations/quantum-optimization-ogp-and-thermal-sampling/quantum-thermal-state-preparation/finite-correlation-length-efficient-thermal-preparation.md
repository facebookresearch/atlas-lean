# Brandão–Kastoryano efficient thermal-state preparation from finite correlation length

For any finite-range bounded local Hamiltonian on a $D$-dimensional lattice whose Gibbs state is uniformly clustering and uniformly Markov on every induced sublattice, a depth-$O(D)$ circuit of quasi-local CPTP channels of range $O(\log(N/\eta))$ prepares $\sigma_\beta$ to trace-distance error $\eta$.

Let $H = \sum_X h_X$ be a finite-range, bounded-strength (not necessarily commuting) local Hamiltonian on a $D$-dimensional lattice $\Lambda \subset \mathbb{Z}^D$ of side length $L$ ($N = L^D$ qudits), with Gibbs state $\sigma_\beta = e^{-\beta H} / Z(\beta)$ at inverse temperature $\beta > 0$. Suppose that $(H, \beta)$ holds uniformly across every induced sublattice $R \subseteq \Lambda$:

1. (Uniform $\varepsilon(\ell)$-clustering) On every sublattice $R$, the Gibbs state $\sigma_R$ has connected correlations bounded by $\varepsilon(\ell)$ between regions separated by distance at least $\ell$ (which via quantum belief propagation implies local indistinguishability with error $\gamma(\ell/2)$).
2. (Uniform $\delta(\ell)$-Markov property) On every sublattice $R$ and every tripartition $A B C = R$ where $B$ shields $A$ from $C$ by distance at least $\ell$, the conditional mutual information satisfies $I(A : C \mid B)_{\sigma_R} \le \delta(\ell)$.

Then (Brandão and Kastoryano 2019, §3.2 main preparation theorem) for every buffer width $\ell \ge 1$, there exists a quantum channel $\mathcal{F}$ realized as a **depth-$(D+1)$ mixed quantum circuit of quasi-local CPTP channels of range $O(\ell)$** such that for every initial state $\psi$,

$$
\bigl\|\mathcal{F}(\psi) - \sigma_\beta\bigr\|_1 \le c_D \, L^D \bigl(\delta(\ell) + \varepsilon(\ell/2) + \gamma(\ell/2)\bigr).
$$

When $\varepsilon(\ell)$ and $\delta(\ell)$ decay exponentially in $\ell$, choosing $\ell = O(\log(N / \eta))$ prepares $\sigma_\beta$ to trace-distance error $\eta \in (0, 1)$.

## Depends on

- [High-temperature quantum Gibbs clustering and approximate Markov property](quantum-gibbs-state-clustering-and-markov-property.md)
- [Finite-range and exponentially decaying quantum lattice spin systems](../../../../QuantumInformation/quantum-states-distances-and-entropy/lieb-robinson-bounds-and-area-laws/finite-range-quantum-lattice-spin-system.md)
- [Lieb–Robinson velocity bound for quantum spin systems](../../../../QuantumInformation/quantum-states-distances-and-entropy/lieb-robinson-bounds-and-area-laws/lieb-robinson-velocity-bound.md)
- [Quantum channel](../../../../QuantumInformation/quantum-operations/quantum-channel.md)

## Proof depends on

- [High-temperature quantum Gibbs clustering and approximate Markov property](quantum-gibbs-state-clustering-and-markov-property.md)
- [Lieb–Robinson velocity bound for quantum spin systems](../../../../QuantumInformation/quantum-states-distances-and-entropy/lieb-robinson-bounds-and-area-laws/lieb-robinson-velocity-bound.md)
- [Quantum channel](../../../../QuantumInformation/quantum-operations/quantum-channel.md)

## Expansion

Decompose into: (a) local indistinguishability of Gibbs marginals from uniform exponential correlation decay via quantum belief propagation; (b) Fawzi–Renner / Sutter–Fawzi–Renner rotated Petz recovery channel reconstructing $\sigma_{ABC}$ from $\sigma_{AB}$ with trace-distance error controlled by $\sqrt{I(A : C \mid B)}$; and (c) $(D+1)$-layer parallel checkerboard patching of overlapping $O(\ell)$-range quasi-local channels across $\mathbb{Z}^D$.

## Sources

- F. G. S. L. Brandão and M. J. Kastoryano, *Finite correlation length implies efficient preparation of quantum thermal states*, Communications in Mathematical Physics 365(1) (2019), 1–16, §3.1–§3.2, [DOI:10.1007/s00220-018-3150-8](https://doi.org/10.1007/s00220-018-3150-8).
