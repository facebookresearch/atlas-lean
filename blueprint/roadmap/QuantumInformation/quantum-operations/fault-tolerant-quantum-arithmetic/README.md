# Fault-tolerant quantum arithmetic

Compiling Shor's factoring algorithm onto fault-tolerant hardware turns on qubit width, non-Clifford Toffoli and $T$-gate counts, and physical space-time volume. This topic covers Cuccaro, Takahashi, Draper–Beauregard, and Gidney adders, semiclassical QFT, QROM, windowed modular exponentiation, resource lower bounds, and biased-noise space-time overhead.

- [In-place ripple-carry addition and MAJ/UMA reversible gates](in-place-ripple-carry-addition-and-maj-uma-gates.md)
- [Cuccaro one-ancilla ripple-carry quantum adder](cuccaro-one-ancilla-ripple-carry-quantum-adder.md)
- [Takahashi–Tani–Kunihiro zero-ancilla ripple-carry quantum adder](takahashi-zero-ancilla-ripple-carry-adder.md)
- [Draper quantum Fourier-transform phase adder](draper-qft-phase-adder.md)
- [Griffiths–Niu semiclassical single-qubit iterative quantum Fourier transform](semiclassical-single-qubit-iterative-qft.md)
- [Beauregard $2n + 3$-qubit QFT modular exponentiation circuit for Shor's algorithm](beauregard-2n-plus-3-qubit-shor-modular-exponentiation.md)
- [Exact $T$-count and $T$-depth bounds for Toffoli over Clifford+$T$](exact-t-count-of-unitary-toffoli-over-clifford-plus-t.md)
- [Gidney temporary logical-AND gadget and zero-$T$ measurement uncomputation](gidney-temporary-logical-and-and-zero-t-uncomputation.md)
- [Gidney $4n - 4$ $T$-gate ripple-carry quantum adder](gidney-4n-t-ripple-carry-quantum-adder.md)
- [Quantum read-only memory (QROM) unary-iteration table lookup](qrom-unary-iteration-table-lookup.md)
- [Windowed modular multiplication and exponentiation](windowed-modular-multiplication-and-exponentiation.md)
- [Optimal window sizing and $O(n^3 / \log^2 n)$ Toffoli count for windowed modular exponentiation](optimal-window-size-and-asymptotic-toffoli-count-for-windowed-shor.md)
- [Qubit-count and Toffoli-count upper bounds for $n$-bit Shor factoring](toffoli-and-qubit-count-upper-bounds-for-n-bit-factoring.md)
- [Qubit-count and bounded-fan-in gate/depth lower bounds for reversible arithmetic](qubit-count-and-fan-in-lower-bounds-for-reversible-arithmetic.md)
- [Stabilizer-nullity lower bound on non-Clifford $T$-count](stabilizer-nullity-lower-bound-on-non-clifford-t-count.md)
- [Magic-state distillation versus biased-noise native Toffoli space-time overhead](magic-state-distillation-vs-biased-noise-native-toffoli-overhead.md)
- [Space-time overhead of $n$-bit Shor factoring under biased-noise Toffoli gates](space-time-overhead-of-shor-factoring-under-biased-noise-toffoli-gates.md)
- [End-to-end fault-tolerant Shor compilation and optimal space-time tradeoffs](end-to-end-fault-tolerant-shor-compilation-and-space-time-tradeoffs.md)

## Related topics

- [Quantum Fourier transform](../quantum-fourier-transform/README.md): exact QFT matrix and circuit decomposition.
- [Shor's order-finding algorithm](../../../ComputerScience/quantum-algorithms/shor-s-order-finding-algorithm/README.md): period finding, continued fractions, and order-to-factor reduction.
- [Fault-tolerant gates](../../quantum-error-correction/fault-tolerant-gates/README.md): magic-state distillation and gate teleportation.

## Sources

- S. Beauregard, *Circuit for Shor's algorithm using $2n+3$ qubits*, Quantum Inf. Comput. 3 (2003), 175–185. [https://doi.org/10.26421/QIC3.2-8](https://doi.org/10.26421/QIC3.2-8)
- C. Gidney, *Halving the cost of quantum addition*, Quantum 2 (2018), 74. [https://doi.org/10.22331/q-2018-06-18-74](https://doi.org/10.22331/q-2018-06-18-74)
- C. Gidney and M. Ekerå, *How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits*, Quantum 5 (2021), 433. [https://doi.org/10.22331/q-2021-04-15-433](https://doi.org/10.22331/q-2021-04-15-433)
