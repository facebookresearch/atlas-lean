# Kerr-cat bias-preserving entangling gates and counter-diabatic acceleration

In Hamiltonian-stabilized Kerr-cat qubits, beam-splitter coupling induces bias-preserving $ZZ(\theta)$ rotations while conditional Kerr drives and counter-diabatic shaping accelerate bias-preserving $\mathrm{CNOT}$ gates beyond the bare adiabatic $O(1/(K|\alpha|^2 T))$ leakage limit.

Consider two Kerr-cat oscillators stabilized by $H_{K,1} + H_{K,2}$ ($K > 0$, $|\alpha| > 0$) coupled via a tunable beam-splitter interaction $H_{ZZ} = g(a_1^\dagger a_2 + a_1 a_2^\dagger)$ or time-dependent conditional two-photon drives implementing $\mathrm{CNOT}$.

**(Frontier Umbrella Statement).** Under weak beam-splitter coupling $|g| \ll 4 K |\alpha|^2$, the projected Hamiltonian inside $\mathcal{C}_\alpha^{\otimes 2}$ realizes a bias-preserving $ZZ(\theta)$ gate via $P_{\mathcal{C}} H_{ZZ} P_{\mathcal{C}} = 2 g |\alpha|^2 \bar{Z}_1 \bar{Z}_2 + O(g|\alpha|^2 e^{-2|\alpha|^2})$, while adding counter-diabatic (gauge-potential / DRAG-like) control terms suppresses non-adiabatic leakage into the excited Kerr-cat levels during bias-preserving $\mathrm{CNOT}$ and $X$ gates, improving the fidelity-speed tradeoff under single-photon loss (Puri et al. 2020; Xu et al. 2022).

## Expansion

This is an umbrella frontier node. A complete expansion adds self-contained pages for:

- **Projected $ZZ(\theta)$ gate for Kerr cats:** Exact evaluation of $P_{\mathcal{C}_\alpha}^{\otimes 2}(a_1^\dagger a_2 + a_1 a_2^\dagger)P_{\mathcal{C}_\alpha}^{\otimes 2}$ and second-order leakage bounds in $g / (4 K |\alpha|^2)$ (Puri et al. 2020, Section 2; Grimm et al. 2020).
- **Kerr-cat topological $\mathrm{CNOT}$ and derivative-removal (counter-diabatic) control:** Exact adiabatic gauge potential eliminating first-order diabatic transitions out of the rotating Kerr-cat manifold and reducing gate times without losing exponential bit-flip bias (Xu et al. 2022, Phys. Rev. Research 4, 013082).
- **Noisy circuit-level gate error budget:** Explicit channel-fidelity and bias-preservation bounds under simultaneous single-photon loss, thermal excitation, and residual cross-Kerr coupling.

## Depends on

- [Kerr-cat displaced-frame Hamiltonian and asymptotic energy gap](../driven-dissipative-and-kerr-cat-qubits/kerr-cat-displaced-frame-energy-gap.md)
- [Topological bias-preserving CNOT gate on cat qubits and continuous-variable bypass](topological-bias-preserving-cnot-on-cat-qubits.md)
- [Non-adiabatic gate error scaling and optimal gate duration for dissipative cat gates](non-adiabatic-gate-error-scaling-and-optimal-gate-duration.md)

## Proof depends on

- [Kerr-cat displaced-frame Hamiltonian and asymptotic energy gap](../driven-dissipative-and-kerr-cat-qubits/kerr-cat-displaced-frame-energy-gap.md)
- [Non-adiabatic gate error scaling and optimal gate duration for dissipative cat gates](non-adiabatic-gate-error-scaling-and-optimal-gate-duration.md)

## Sources

- S. Puri et al., *Bias-preserving gates with stabilized cat qubits*, Sci. Adv. 6 (2020), eaay5901, Sections 2–3. [https://doi.org/10.1126/sciadv.aay5901](https://doi.org/10.1126/sciadv.aay5901)
- Q. Xu, J. K. Iverson, F. G. S. L. Brandão and L. Jiang, *Engineering fast bias-preserving gates on stabilized cat qubits*, Phys. Rev. Research 4 (2022), 013082. [https://doi.org/10.1103/PhysRevResearch.4.013082](https://doi.org/10.1103/PhysRevResearch.4.013082)
