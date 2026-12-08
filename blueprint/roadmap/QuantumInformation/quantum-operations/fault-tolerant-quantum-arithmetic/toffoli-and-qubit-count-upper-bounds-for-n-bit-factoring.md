# Qubit-count and Toffoli-count upper bounds for $n$-bit Shor factoring

Compiling $n$-bit integer factoring ($2^{n-1} \le N < 2^n$) via Shor's algorithm admits explicit space–time tradeoffs: $2n + 3$ qubits with $O(n^3 \log(n/\varepsilon))$ QFT gates (Beauregard), $2n + 2$ qubits with $O(n^3 \log n)$ Toffolis (Häner–Roetteler–Svore), and $3n + o(n)$ qubits with $O(n^3 / \log^2 n)$ Toffolis (Gidney–Ekerå).

Let $N = pq$ be an $n$-bit odd semiprime ($2^{n-1} \le N < 2^n$, $n \ge 4$) and fix a constant failure tolerance $\delta \in (0, 1/2)$ and circuit approximation error $\varepsilon \in (0, 1/2)$.

**(Theorem, Beauregard 2003; Häner–Roetteler–Svore 2017; Gidney–Ekerå 2021).** Factoring $N$ with success probability at least $1 - \delta$ via quantum order finding (or Ekerå–Håstad short discrete logarithms) admits the following logical compilation upper bounds:

**(1) Minimum-qubit QFT compilation (Beauregard 2003).** Using Draper's QFT modular adder truncated to circuit approximation error $\varepsilon > 0$ and the Griffiths–Niu semiclassical QFT achieves

$$
Q = 2n + 3 \text{ logical qubits}, \qquad G = O\bigl(n^3 \log(n/\varepsilon)\bigr) \text{ elementary gates}
$$

(with $T$-count dominated by Clifford+$T$ synthesis of the $O(n^3 \log(n/\varepsilon))$ small controlled-phase rotations).

**(2) Minimum-qubit Toffoli-only compilation (Häner–Roetteler–Svore 2017, Theorem 1).** Replacing QFT adders with in-place ripple-carry adders and dirty-ancilla carry-lookup comparators eliminates small-angle rotation synthesis entirely, achieving

$$
Q = 2n + 2 \text{ logical qubits}, \qquad N_{\mathrm{CCX}} = O(n^3 \log n) \text{ Toffoli gates}, \qquad D = O(n^3) \text{ depth}.
$$

**(3) Low-Toffoli windowed compilation (Gidney–Ekerå 2021).** Combining windowed modular exponentiation ($c_e, c_m = \Theta(\log n)$), Gidney's $4n$-T adders, coset representation of modular residues, oblivious carry runways, and Ekerå–Håstad short discrete-logarithm exponent length $m \approx 1.5 n$ achieves

$$
Q = 3n + o(n) \text{ logical qubits}, \qquad N_{\mathrm{CCX}} = O\!\left(\frac{n^3}{\log^2 n}\right) \text{ Toffoli / logical-AND gates}.
$$

At practical cryptographic sizes with fixed window choices, Gidney–Ekerå (2021, Section 3) fit the combined Toffoli+$T/2$ count as $\approx 0.3\, n^3 + 0.0005\, n^3 \log_2 n$ (distinct from the asymptotic $O(n^3/\log^2 n)$ scaling obtained when $c_e, c_m$ grow as $\frac{1}{2}\log_2 n$), giving $\approx 2.7 \times 10^9$ Toffoli+$T/2$ operations on $6189$ logical qubits at $n = 2048$.

## Proof sketch

Each bound composes the corresponding modular-exponentiation circuit with the Shor order-finding outcome-recovery probability bound and order-to-factor reduction (requiring $O(\log(1/\delta))$ independent repetitions or a single high-probability run in the Ekerå–Håstad reduction). Bounds (1) and (3) follow directly from Beauregard's $2n + 3$-qubit circuit and optimal windowed modular exponentiation respectively; bound (2) follows from Häner–Roetteler–Svore's in-place controlled constant modular multiplier on $2n + 1$ data/accumulator qubits plus $1$ semiclassical control qubit, where divide-and-conquer dirty-ancilla addition introduces a $\log n$ factor in Toffoli count while keeping depth $O(n^3)$.

## Depends on

- [Beauregard $2n + 3$-qubit QFT modular exponentiation circuit for Shor's algorithm](beauregard-2n-plus-3-qubit-shor-modular-exponentiation.md)
- [Optimal window sizing and $O(n^3 / \log^2 n)$ Toffoli count for windowed modular exponentiation](optimal-window-size-and-asymptotic-toffoli-count-for-windowed-shor.md)
- [Shor period finding: outcome distribution and order recovery](../../../ComputerScience/quantum-algorithms/shor-period-finding-outcome-distribution-and-order-recovery.md)
- [Shor's order-to-factor reduction](../../../ComputerScience/quantum-algorithms/shor-s-reduction-of-factoring-to-order-finding/gcd-factor-of-order.md)

## Proof depends on

- [Beauregard $2n + 3$-qubit QFT modular exponentiation circuit for Shor's algorithm](beauregard-2n-plus-3-qubit-shor-modular-exponentiation.md)
- [Optimal window sizing and $O(n^3 / \log^2 n)$ Toffoli count for windowed modular exponentiation](optimal-window-size-and-asymptotic-toffoli-count-for-windowed-shor.md)
- [Shor success budget after approximation and repetition](../../../ComputerScience/quantum-algorithms/shor-success-budget-after-approximation-and-repetition.md)

## Sources

- S. Beauregard, *Circuit for Shor's algorithm using $2n+3$ qubits*, Quantum Inf. Comput. 3 (2003), 175–185. [https://doi.org/10.26421/QIC3.2-8](https://doi.org/10.26421/QIC3.2-8)
- T. Häner, M. Roetteler and K. M. Svore, *Factoring using $2n+2$ qubits with Toffoli based modular multiplication*, Quantum Inf. Comput. 17 (2017), 673–684, Theorem 1. [https://doi.org/10.26421/QIC17.7-8-7](https://doi.org/10.26421/QIC17.7-8-7)
- C. Gidney and M. Ekerå, *How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits*, Quantum 5 (2021), 433, Sections 2–3. [https://doi.org/10.22331/q-2021-04-15-433](https://doi.org/10.22331/q-2021-04-15-433)
