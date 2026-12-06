# Constant-overhead fault-tolerant quantum computation with quantum LDPC codes

Assuming noiseless, instantaneous classical computation for decoding, constant-rate quantum LDPC codes with distance $d = \omega(\log n)$ and a fault-tolerant decoder below threshold enable fault-tolerant simulation of polynomial-size $N$-qubit circuits with constant space overhead $O(1)$ physical qubits per logical qubit.

Let $\{\mathcal{C}_m\}$ be a family of $[[n_m, k_m, d_m]]$ quantum LDPC codes with constant check weight, constant encoding rate $k_m / n_m \ge R_0 > 0$, growing distance $d_m = \omega(\log n_m)$, and a fault-tolerant syndrome-extraction and decoding procedure achieving logical failure probability decaying superpolynomially in $n_m$ below a positive gate-noise threshold $p_{\mathrm{th}} > 0$ (as realized, for example, by quantum expander codes with single-shot small-set-flip decoding).

(Gottesman 2014; Fawzi–Grospellier–Leverrier 2018) Assuming noiseless, instantaneous classical side-computation for syndrome decoding, there exists a positive noise threshold $p_0 > 0$ and a constant space-overhead factor $C > 0$ such that under local stochastic circuit noise of rate $p < p_0$, every quantum circuit on $N$ qubits and depth $T = \operatorname{poly}(N)$ can be simulated to total variation distance $\varepsilon > 0$ using at most $C N + o(N)$ physical qubits (asymptotic qubit overhead $C = O(1)$ independent of $N$ and $T$).

## Expansion

This is an umbrella frontier fault-tolerance theorem. A complete expansion adds pages for:

- Fault-tolerant gate teleportation into high-rate LDPC code blocks using auxiliary concatenated-code ancilla blocks of sublinear size $o(N)$ (Gottesman 2014, Sections 4–6), so that the overhead of the auxiliary blocks vanishes asymptotically while supplying universal logical gates.
- Analysis of single-shot syndrome-extraction circuits on quantum expander codes under circuit-level gate noise (Fawzi–Grospellier–Leverrier 2018, Section 5), bounding error propagation across bounded-weight CNOT schedules.

## Depends on

- [The threshold theorem](../fault-tolerance-and-threshold/threshold-theorem.md)
- [Quantum LDPC code families and asymptotically good quantum codes](../homological-quantum-ldpc-codes/quantum-ldpc-code-families-and-good-codes.md)
- [Stochastic threshold and single-shot decoding of quantum expander codes](stochastic-threshold-and-single-shot-decoding-of-quantum-expander-codes.md)

## Proof depends on

- [The threshold theorem](../fault-tolerance-and-threshold/threshold-theorem.md)
- [Stochastic threshold and single-shot decoding of quantum expander codes](stochastic-threshold-and-single-shot-decoding-of-quantum-expander-codes.md)
- [Gate teleportation](../fault-tolerant-gates/gate-teleportation.md)

## Sources

- D. Gottesman, *Fault-tolerant quantum computation with constant overhead*, Quantum Inf. Comput. 14 (2014), 1338–1372, Theorem 1. <https://doi.org/10.26421/QIC14.15-16-5>
- O. Fawzi, A. Grospellier and A. Leverrier, *Constant overhead quantum fault-tolerance with quantum expander codes*, Proc. 59th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2018), 743–754, Theorem 3. <https://doi.org/10.1109/FOCS.2018.00076>
