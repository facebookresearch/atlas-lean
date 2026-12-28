# Clean reversible comparator with a constant

Use the gate set NOT, CNOT and Toffoli, and call an ancilla clean if it starts and ends in $0$. There is a constant $K$ such that for every width $w \ge 1$ and every
integer $c$ with $0 \le c \le 2^w$ there is a circuit with at most $Kw$ gates and at most $Kw$ clean ancillas mapping

$$\lvert r \rangle \lvert t \rangle \longmapsto \lvert r \rangle \lvert t \oplus [r < c] \rangle$$

for every $w$-bit number $r$ and every bit $t$. For $c = 0$ it acts as the identity and for $c = 2^w$ as an unconditional NOT on the target.

## Depends on

- [Unitary evolution and elementary gates](../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md), for the gates NOT ($X$), CNOT and Toffoli

## Proof depends on

- [The comparator decides strict numerical order](../../../TheoryOfComputation/circuit-complexity/circuit-constructions-and-gate-bases/binary-greater-than/binary-greater-than-computes.md), for $c < 2^w$
- [Gate count for strict comparison](../../../TheoryOfComputation/circuit-complexity/circuit-constructions-and-gate-bases/binary-greater-than/size-binary-greater-than.md)
- [Reversible simulation of classical circuits](../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/reversible-simulation-of-classical-circuits.md)

## Expansion

A good expansion gives the circuit for $1 \le c < 2^w$ a page with explicit numbers of gates and ancillas, which needs explicit numbers for the
reversible simulation, and treats $c = 0$ and $c = 2^w$ apart.

## Sources

- The result is derived here from the pages listed above.
