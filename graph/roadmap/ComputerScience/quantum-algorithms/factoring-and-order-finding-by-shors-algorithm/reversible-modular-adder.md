# Reversible modular adder

Fix the gate set NOT, CNOT and Toffoli, count gates, and call an ancilla clean if it starts and ends in $0$. Let
$N \ge 1$ and let $n \in \mathbb{N}$ with $2^n \ge N$. There is a circuit over this gate set on two $n$-bit registers and
$O(n)$ clean ancillas, with $O(n)$ gates, that realizes the permutation of the basis states of the two registers mapping
$\lvert a, b \rangle$ to $\lvert a, (a + b) \bmod N \rangle$ whenever $0 \le a, b < N$ and leaving $\lvert a, b \rangle$ unchanged
otherwise. For each fixed $a < N$, $b \mapsto (a + b) \bmod N$ is a bijection of $\{0, \dots, N-1\}$, so this assignment is
a permutation; the arithmetic contract alone, stated only on valid residues, does not determine a reversible circuit,
and being a permutation does not by itself bound the circuit size.

One construction: compute into a fresh ancilla a flag recording $a < N$ and $b < N$, by a comparator circuit. Every
following step is controlled by the flag: compute $s = (a + b) \bmod N$ into a fresh register by reversibly simulating
linear-size Boolean addition, comparison and subtraction circuits; erase $b$ by adding into the $b$ register, bitwise
modulo $2$, the value $(s - a) \bmod N = b$, computed reversibly with scratch space that is then uncomputed; exchange the
two registers. Since $(a, (a + b) \bmod N)$ is again a pair of valid residues, the flag is then erased by recomputing the
same comparison on the final registers. On invalid inputs nothing is changed. Each step uses $O(n)$ gates and clean
ancillas.

For $n = 0$, which forces $N = 1$, the registers are empty and the circuit has no gates.

## Depends on

- [Unitary evolution and elementary gates](../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md), for the gates NOT ($X$), CNOT and Toffoli

## Proof depends on

- [Reversible simulation of classical circuits](../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/reversible-simulation-of-classical-circuits.md)
- [Size of the ripple-carry adder](../../../TheoryOfComputation/circuit-complexity/circuit-constructions-and-gate-bases/ripple-carry-adder/ripple-carry-adder-size.md)
- [Sum bits of the ripple-carry adder](../../../TheoryOfComputation/circuit-complexity/circuit-constructions-and-gate-bases/ripple-carry-adder/ripple-carry-adder-sum.md) and
  [its carry out](../../../TheoryOfComputation/circuit-complexity/circuit-constructions-and-gate-bases/ripple-carry-adder/ripple-carry-adder-carry.md), for the $n + 1$ bits of a sum
- [The ripple-carry adder subtracts](../../../TheoryOfComputation/circuit-complexity/circuit-constructions-and-gate-bases/two-s-complement-subtraction-and-overflow/ripple-carry-adder-sub.md), for differences modulo a power of $2$
- [The comparator decides strict numerical order](../../../TheoryOfComputation/circuit-complexity/circuit-constructions-and-gate-bases/binary-greater-than/binary-greater-than-computes.md) and
  [its gate count](../../../TheoryOfComputation/circuit-complexity/circuit-constructions-and-gate-bases/binary-greater-than/size-binary-greater-than.md)
- [Clean reversible comparator with a constant](clean-comparator-with-a-constant.md)

## Sources

- P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a quantum
  computer*, SIAM Journal on Computing 26 (1997); arXiv:quant-ph/9508027v2, Section 3.
  <https://arxiv.org/abs/quant-ph/9508027>
- V. Vedral, A. Barenco and A. Ekert, *Quantum networks for elementary arithmetic operations*, Physical Review A 54 (1996), 147;
  arXiv:quant-ph/9511018, Section III.B, for the adder modulo $N$ on two registers (not read; unverified).
  <https://arxiv.org/abs/quant-ph/9511018>
