# Space-time overhead of $n$-bit Shor factoring under biased-noise Toffoli gates

Compiling windowed $n$-bit Shor factoring ($Q_L = O(n)$ logical qubits, $N_{\mathrm{CCX}} = O(n^3 / \log^2 n)$ Toffoli gates) onto a biased-noise 1D repetition-code architecture below threshold and below the circuit bit-flip floor suffices with $O(n \log(n/\varepsilon))$ physical qubits and $O(n^4 \log^2(n/\varepsilon) / \log^2 n)$ space-time volume.

Consider compiling $n$-bit Shor factoring ($2^{n-1} \le N < 2^n$, $n \ge 4$) to total circuit failure probability at most $\varepsilon \in (0, 1/2)$ using windowed modular exponentiation with $Q_L(n) = O(n)$ logical qubits and $N_{\mathrm{CCX}}(n) = O(n^3 / \log^2 n)$ logical Toffoli gates.

**(Theorem, Derived Scaling from Gidney–Ekerå 2021, Guillaud–Mirrahimi 2021, and Gouzien et al. 2023).** Suppose a biased-noise architecture with native bias-preserving Toffoli gates operates with fixed physical phase-flip rate $p_Z \in (0, p_{\mathrm{th}, Z})$ strictly below its circuit-level threshold $p_{\mathrm{th}, Z} > 0$ (bounded away from both $0$ and $p_{\mathrm{th}, Z}$, so $0 < r_{\min} \le p_Z / p_{\mathrm{th}, Z} \le r_{\max} < 1$), so that achieving per-gate logical phase-flip error $\varepsilon_{\mathrm{gate}} = \varepsilon / (2 Q_L(n) N_{\mathrm{CCX}}(n))$ uses repetition distance

$$
d_Z = \Theta\!\left(\frac{\ln\bigl(Q_L(n) N_{\mathrm{CCX}}(n) / \varepsilon\bigr)}{\ln(p_{\mathrm{th}, Z} / p_Z)}\right) = \Theta\bigl(\log(n / \varepsilon)\bigr).
$$

**(1) Biased-noise 1D repetition-code regime.** Assume as an independent hardware hypothesis that the physical bit-flip rate $p_X$ satisfies the circuit-level bit-flip floor condition

$$
p_X \le \frac{c\, \varepsilon}{Q_L(n)\, N_{\mathrm{CCX}}(n)\, d_Z^2} = O\!\left(\frac{\varepsilon \log^2 n}{n^4 \log^2(n/\varepsilon)}\right)
$$

(note: for stabilized cat qubits, achieving $p_X = O(e^{-2|\alpha|^2})$ below this floor requires $|\alpha|^2 = \Theta(\log(n/\varepsilon))$, which simultaneously keeps $p_Z \propto (\kappa_1 / \kappa_2)|\alpha|^2$ below threshold only if the hardware ratio satisfies $\kappa_1 / \kappa_2 = O(1 / \log(n/\varepsilon))$; otherwise an outer 2D rectangular code is required). Under this floor hypothesis, a 1D distance-$d_Z$ repetition code suffices without 2D $X$-correction or $T$-state distillation factories, yielding

$$
Q_{\mathrm{phys}}^{\mathrm{rep}} = O\bigl(Q_L(n)\, d_Z\bigr) = O\bigl(n \log(n/\varepsilon)\bigr), \qquad V_{\mathrm{ST}}^{\mathrm{rep}} = O\bigl(Q_L(n)\, N_{\mathrm{CCX}}(n)\, d_Z^2\bigr) = O\!\left(\frac{n^4 \log^2(n/\varepsilon)}{\log^2 n}\right).
$$

**(2) Comparison with isotropic 2D surface-code compilation.** Under isotropic 2D surface codes at distance $d = \Theta(\log(n/\varepsilon))$, each logical qubit occupies $\Theta(d^2)$ physical qubits and each logical cycle takes $\Theta(d)$ rounds, giving

$$
Q_{\mathrm{phys}}^{\mathrm{surf}} = O\bigl(n \log^2(n/\varepsilon)\bigr), \qquad V_{\mathrm{ST}}^{\mathrm{surf}} = O\!\left(\frac{n^4 \log^3(n/\varepsilon)}{\log^2 n}\right)
$$

(plus magic-state factory footprint). Thus biased-noise native-Toffoli architectures achieve an asymptotic saving of $\Theta(\log(n/\varepsilon))$ in both physical qubit count and total space-time volume whenever the bit-flip floor and phase-flip threshold hypotheses hold simultaneously. Concrete cryptographic architectural benchmarks illustrate these tradeoffs: Gidney–Ekerå (2021) compile RSA-2048 onto $\approx 2 \times 10^7$ isotropic surface-code qubits in $8$ hours; Gouzien–Sangouard (2021) factor RSA-2048 in $177$ days using $13\,436$ surface-code qubits paired with a multimode memory; and Gouzien et al. (2023) compile $256$-bit elliptic-curve discrete logarithms onto $126\,133$ repetition-cat modes in $9$ hours.

## Proof sketch

By a union bound over the $O(Q_L(n) N_{\mathrm{CCX}}(n))$ logical spacetime locations, keeping the total circuit failure probability below $\varepsilon$ requires per-location logical $Z$-error $\le \varepsilon / (2 Q_L N_{\mathrm{CCX}})$ and per-location logical $X$-error $\le \varepsilon / (2 Q_L N_{\mathrm{CCX}})$. Since the repetition-code logical $Z$-error decays as $O((p_Z / p_{\mathrm{th}, Z})^{(d_Z + 1)/2})$ with $p_Z / p_{\mathrm{th}, Z} \le r < 1$, solving for $d_Z$ gives $d_Z = \Theta(\log(n^4 / \varepsilon)) = \Theta(\log(n/\varepsilon))$. Each logical qubit requires $O(d_Z)$ physical qubits and each of the $N_{\mathrm{CCX}}(n)$ sequential Toffoli layers takes $O(d_Z)$ code cycles, giving total physical qubits $O(Q_L d_Z)$ and space-time volume $O(Q_L N_{\mathrm{CCX}} d_Z^2)$. Under the stated bit-flip floor bound on $p_X$, the accumulated bit-flip probability across all $O(Q_L N_{\mathrm{CCX}} d_Z^2)$ physical qubit-cycles remains at most $\varepsilon / 2$. Replacing $O(d_Z)$ physical qubits per logical qubit by $O(d^2)$ yields the isotropic 2D surface-code bounds.

## Depends on

- [Qubit-count and Toffoli-count upper bounds for $n$-bit Shor factoring](toffoli-and-qubit-count-upper-bounds-for-n-bit-factoring.md)
- [Magic-state distillation versus biased-noise native Toffoli space-time overhead](magic-state-distillation-vs-biased-noise-native-toffoli-overhead.md)
- [The threshold theorem](../../quantum-error-correction/fault-tolerance-and-threshold/threshold-theorem.md)
- [Bosonic cat codes and photon-number parity](../../quantum-error-correction/bosonic-codes/bosonic-cat-codes-and-photon-number-parity.md)

## Proof depends on

- [Qubit-count and Toffoli-count upper bounds for $n$-bit Shor factoring](toffoli-and-qubit-count-upper-bounds-for-n-bit-factoring.md)
- [Magic-state distillation versus biased-noise native Toffoli space-time overhead](magic-state-distillation-vs-biased-noise-native-toffoli-overhead.md)
- [The threshold theorem](../../quantum-error-correction/fault-tolerance-and-threshold/threshold-theorem.md)

## Sources

- C. Gidney and M. Ekerå, *How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits*, Quantum 5 (2021), 433, Sections 2–4. [https://doi.org/10.22331/q-2021-04-15-433](https://doi.org/10.22331/q-2021-04-15-433)
- J. Guillaud and M. Mirrahimi, *Error rates and resource overheads of repetition cat qubits*, Phys. Rev. A 103 (2021), 042413, Section V. [https://doi.org/10.1103/PhysRevA.103.042413](https://doi.org/10.1103/PhysRevA.103.042413)
- É. Gouzien and N. Sangouard, *Factoring 2048-bit RSA Integers in 177 Days with 13 436 Qubits and a Multimode Memory*, Phys. Rev. Lett. 127 (2021), 140503. [https://doi.org/10.1103/PhysRevLett.127.140503](https://doi.org/10.1103/PhysRevLett.127.140503)
- E. Gouzien, D. Ruiz, F.-M. Le Régent, J. Guillaud and N. Sangouard, *Performance Analysis of a Repetition Cat Code Architecture: Computing 256-bit Elliptic Curve Logarithm in 9 Hours with 126 133 Cat Qubits*, Phys. Rev. Lett. 131 (2023), 040602. [https://doi.org/10.1103/PhysRevLett.131.040602](https://doi.org/10.1103/PhysRevLett.131.040602)
