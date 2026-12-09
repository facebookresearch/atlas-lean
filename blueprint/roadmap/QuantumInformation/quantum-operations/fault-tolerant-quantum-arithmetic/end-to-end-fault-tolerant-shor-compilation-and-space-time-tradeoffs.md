# End-to-end fault-tolerant Shor compilation and optimal space-time tradeoffs

Unifying windowed modular arithmetic, connectivity-constrained routing, biased-noise native Toffoli versus magic-state factory allocation, and non-Clifford lower bounds characterizes the end-to-end physical space-time volume of fault-tolerant $n$-bit integer factoring across 2D planar, multimode, and quantum LDPC architectures.

Consider the end-to-end fault-tolerant compilation of Shor's factoring algorithm (and Ekerå–Håstad discrete-logarithm factoring) for $n$-bit RSA integers $N = pq$ onto noisy quantum hardware with specified physical connectivity graph, gate error profile $(p_X, p_Y, p_Z)$, and target failure probability $\varepsilon \in (0, 1/2)$.

**(Frontier Umbrella Statement).** Optimizing jointly over arithmetic algorithm (carry-ripple, carry-lookahead, windowed QROM, Karatsuba/Schönhage–Strassen multiplication), QEC architecture (isotropic 2D surface code, rectangular $XZZX$/cat code, bias-tailored qLDPC, or multimode memory), and non-Clifford synthesis (magic-state factories vs. bias-preserving native Toffoli gates) determines the minimal physical space-time volume $V_{\mathrm{ST}}(n, \varepsilon)$ and physical-qubit/runtime Pareto frontier for factoring $n$-bit integers (Gidney–Ekerå 2021; Gouzien–Sangouard 2021; Gouzien et al. 2023; Roffe et al. 2023).

## Expansion

This is an umbrella frontier node. A complete expansion adds self-contained pages for:

- **Oblivious carry runways and coset modular representation:** Formal correctness and error-budget analysis of Gidney's coset encoding of residues modulo $N$ and piecewise carry-runway parallel adders reducing addition depth from $O(n)$ to $O(\log n)$ (Gidney–Ekerå 2021, Section 2).
- **2D nearest-neighbor and multimode routing volume bounds:** Explicit space-time overhead for lattice-surgery routing of windowed modular exponentiation on planar 2D grids versus random-access multimode/qLDPC memory architectures (Gouzien–Sangouard 2021; Gouzien et al. 2023; Roffe et al. 2023).
- **Sub-cubic multiplication in fault-tolerant factoring:** Space–time tradeoff analysis of reversible Karatsuba and FFT-based modular multiplication ($O(n^{1.585})$ and $O(n \log n)$ Toffoli multipliers) versus schoolbook windowed multiplication at finite vs. asymptotic $n$.
- **Bridging exact finite-gate-set factoring:** Connecting approximate windowed fault-tolerant Shor circuits to the exact probability-one finite-gate-set factoring framework.

## Depends on

- [Space-time overhead of $n$-bit Shor factoring under biased-noise Toffoli gates](space-time-overhead-of-shor-factoring-under-biased-noise-toffoli-gates.md)
- [Qubit-count and bounded-fan-in gate/depth lower bounds for reversible arithmetic](qubit-count-and-fan-in-lower-bounds-for-reversible-arithmetic.md)
- [Stabilizer-nullity lower bound on non-Clifford $T$-count](stabilizer-nullity-lower-bound-on-non-clifford-t-count.md)
- [Probability-one complete factoring with a fixed finite quantum gate set](../../../ComputerScience/quantum-algorithms/exact-factoring-over-a-fixed-gate-set.md)

## Proof depends on

- [Space-time overhead of $n$-bit Shor factoring under biased-noise Toffoli gates](space-time-overhead-of-shor-factoring-under-biased-noise-toffoli-gates.md)
- [Qubit-count and bounded-fan-in gate/depth lower bounds for reversible arithmetic](qubit-count-and-fan-in-lower-bounds-for-reversible-arithmetic.md)
- [Stabilizer-nullity lower bound on non-Clifford $T$-count](stabilizer-nullity-lower-bound-on-non-clifford-t-count.md)

## Sources

- C. Gidney and M. Ekerå, *How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits*, Quantum 5 (2021), 433. [https://doi.org/10.22331/q-2021-04-15-433](https://doi.org/10.22331/q-2021-04-15-433)
- É. Gouzien and N. Sangouard, *Factoring 2048-bit RSA Integers in 177 Days with 13 436 Qubits and a Multimode Memory*, Phys. Rev. Lett. 127 (2021), 140503. [https://doi.org/10.1103/PhysRevLett.127.140503](https://doi.org/10.1103/PhysRevLett.127.140503)
- E. Gouzien, D. Ruiz, F.-M. Le Régent, J. Guillaud and N. Sangouard, *Performance Analysis of a Repetition Cat Code Architecture: Computing 256-bit Elliptic Curve Logarithm in 9 Hours with 126 133 Cat Qubits*, Phys. Rev. Lett. 131 (2023), 040602. [https://doi.org/10.1103/PhysRevLett.131.040602](https://doi.org/10.1103/PhysRevLett.131.040602)
- J. Roffe, L. Z. Cohen, A. O. Quintavalle, D. Chandra and E. T. Campbell, *Bias-tailored quantum LDPC codes*, Quantum 7 (2023), 1005. [https://doi.org/10.22331/q-2023-05-15-1005](https://doi.org/10.22331/q-2023-05-15-1005)
