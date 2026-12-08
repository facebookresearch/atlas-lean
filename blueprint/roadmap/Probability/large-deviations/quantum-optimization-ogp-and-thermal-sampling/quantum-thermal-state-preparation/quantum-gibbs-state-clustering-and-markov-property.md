# High-temperature quantum Gibbs clustering and approximate Markov property

Above a universal temperature threshold determined by the lattice interaction degree and norm, every local quantum lattice Gibbs state has exponentially decaying connected correlations, and in 1D (or under clustering) exhibits an approximate quantum Markov property.

Let $H = \sum_{\lambda \in E} h_\lambda$ be a local Hamiltonian on a finite interaction (hyper)graph $(V, E)$ with local interaction strength $J := \max_{\lambda \in E} \|h_\lambda\|_\infty < \infty$ and interaction-graph growth constant $\alpha > 0$ (bounding the number of connected edge animals of size $m$ containing a given edge by $\alpha^m$). Let $\sigma_\beta = e^{-\beta H} / \operatorname{Tr}(e^{-\beta H})$ be its Gibbs state at inverse temperature $\beta > 0$.

1. (High-temperature exponential clustering, Kliesch et al. Theorem 2) Define the universal critical inverse temperature and thermal correlation length

$$
\beta_* := \frac{1}{2 J} \ln\!\left(\frac{1 + \sqrt{1 + 4/\alpha}}{2}\right) > 0, \qquad \xi(\beta) := \Bigl(-\ln\bigl(\alpha \, e^{2|\beta|J}(e^{2|\beta|J} - 1)\bigr)\Bigr)^{-1} > 0 \quad (|\beta| < \beta_*).
$$

Then for every $|\beta| < \beta_*$, every $\tau \in [0, 1]$, and all observables $O_A, O_B$ supported on disjoint regions $A, B \subset V$ with $a := \min(|\partial A|, |\partial B|)$ and $\operatorname{dist}(A, B) \ge L_0(\beta, a) := \xi(\beta) \ln\!\bigl(\frac{a}{\ln(3)(1 - e^{-1/\xi(\beta)})}\bigr)$, the generalized covariance $\operatorname{cov}_\tau^{\sigma_\beta}(O_A, O_B) := \operatorname{Tr}(\sigma_\beta^\tau O_A \sigma_\beta^{1-\tau} O_B) - \operatorname{Tr}(\sigma_\beta O_A)\operatorname{Tr}(\sigma_\beta O_B)$ (which reduces at $\tau = 0$ to the standard connected correlation) satisfies

$$
\bigl|\operatorname{cov}_\tau^{\sigma_\beta}(O_A, O_B)\bigr| \le \frac{4 a}{\ln(3)\bigl(1 - e^{-1/\xi(\beta)}\bigr)} \, \|O_A\|_\infty \, \|O_B\|_\infty \, \exp\!\left(-\frac{\operatorname{dist}(A, B)}{\xi(\beta)}\right).
$$

2. (Quantum approximate Markov characterization) For a $1$D finite-range lattice Hamiltonian at any $\beta > 0$, the conditional mutual information $I(A : C \mid B)_{\sigma_\beta}$ decays sub-exponentially (and exponentially for commuting Hamiltonians) in the width of the shielding region $B$, characterizing thermal states as quantum approximate Markov chains.

## Proof sketch

For part 1, expand $\log \operatorname{Tr}(e^{-\beta H(\lambda)})$ via the Kotecký–Preiss abstract-polymer cluster expansion applied to the Dyson / Taylor expansion of $e^{-\beta H}$; when $\alpha e^{2|\beta|J}(e^{2|\beta|J} - 1) < 1$ (equivalently $|\beta| < \beta_*$), the series converges absolutely and only connected edge animals spanning from $A$ to $B$ contribute to the connected correlator, yielding the decay $e^{-\operatorname{dist}(A,B)/\xi(\beta)}$. Part 2 combines quantum belief propagation with Araki's transfer-matrix bounds on $1$D Gibbs states.

## Depends on

- [Finite-range and exponentially decaying quantum lattice spin systems](../../../../QuantumInformation/quantum-states-distances-and-entropy/lieb-robinson-bounds-and-area-laws/finite-range-quantum-lattice-spin-system.md)
- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)

## Proof depends on

- [Finite-range and exponentially decaying quantum lattice spin systems](../../../../QuantumInformation/quantum-states-distances-and-entropy/lieb-robinson-bounds-and-area-laws/finite-range-quantum-lattice-spin-system.md)
- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)

## Sources

- M. Kliesch, C. Gogolin, M. J. Kastoryano, A. Riera, and J. Eisert, *Locality of temperature*, Physical Review X 4(3) (2014), 031019, Theorem 2, [DOI:10.1103/PhysRevX.4.031019](https://doi.org/10.1103/PhysRevX.4.031019).
- K. Kato and F. G. S. L. Brandão, *Quantum approximate Markov chains are thermal*, Communications in Mathematical Physics 370(1) (2019), 117–149, Theorems 2 and 5, [DOI:10.1007/s00220-019-03485-6](https://doi.org/10.1007/s00220-019-03485-6).
