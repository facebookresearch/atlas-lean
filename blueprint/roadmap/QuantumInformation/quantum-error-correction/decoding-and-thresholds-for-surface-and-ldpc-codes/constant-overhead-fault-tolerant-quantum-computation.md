# Constant-overhead fault-tolerant quantum computation with quantum LDPC codes

Assuming noiseless, instantaneous classical computation for decoding, suitable families of constant-rate quantum LDPC codes with a fault-tolerant decoder below threshold enable fault-tolerant simulation of sufficiently large circuits with constant space overhead $O(1)$ physical qubits per logical qubit.

Let $\{\mathcal{C}_i\}$ be a family of $[[n_i, k_i, d_i]]$ quantum LDPC codes with constant check weight and constant encoding rate satisfying the hypotheses (i)–(iv) of Gottesman (2014), Theorem 1; these include (iii) $0 < n_i - n_{i-1} < n_{i-1}^\beta$ for some $\beta > 0$, and (iv) a fault-tolerant syndrome-extraction and decoding procedure after which the residual errors are local stochastic with rate at most $p_0/3$ and the logical error probability is $O(1/g(n_i))$ for a function $g$; the theorem then fixes $\alpha < 1$ with $0 < \alpha\beta < 1$ and treats circuits of size $f = o(g(n^\alpha))$. Fawzi, Grospellier and Leverrier (2018, the sentence before Theorem 1) show that quantum expander codes with small-set-flip decoding provide such a family.

(Gottesman 2014; Fawzi–Grospellier–Leverrier 2018) Assuming noiseless, instantaneous classical side-computation for syndrome decoding, there exists a positive noise threshold $p_0 > 0$ and a constant space-overhead factor $C > 0$ such that under local stochastic circuit noise of rate $p < p_0$, every sufficiently large quantum circuit (on $N > N_0$ qubits, with $N_0$ depending on $C$, the circuit-size function and $\varepsilon$) of depth $T = \operatorname{poly}(N)$ can be simulated to total variation distance $\varepsilon > 0$ using at most $C N + o(N)$ physical qubits (asymptotic qubit overhead $C = O(1)$ independent of $N$ and $T$).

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
- O. Fawzi, A. Grospellier and A. Leverrier, *Constant overhead quantum fault-tolerance with quantum expander codes*, Proc. 59th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2018), 743–754, Theorem 1 and the sentence before it. <https://doi.org/10.1109/FOCS.2018.00076>
