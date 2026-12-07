# Path-sum expansion of quantum circuit amplitudes

Let $g_1, \dots, g_T$, with $T \ge 0$, be a circuit of well-formed 2-local gates on $N$ qubits: gate $g_k$ acts on two
qubits $i_k < j_k < N$ by a unitary $4 \times 4$ matrix whose entries are complex numbers with rational real and
imaginary parts, and $U_k$ is its $2^N \times 2^N$ matrix in the computational basis, the identity on the other qubits.
Let $U = U_T \cdots U_1$, which applies $g_1$ first. For every state $\psi \in \mathbb{C}^{2^N}$ and every computational
basis state $y$,

$$(U\psi)_y = \sum_{x} A(y, x)\, \psi_x, \qquad A(y, x) = \sum_{z_1, \dots, z_{T-1}} \langle y | U_T | z_{T-1}\rangle \cdots
\langle z_2 | U_2 | z_1\rangle \langle z_1 | U_1 | x\rangle,$$

where $x$ runs over the computational basis states and $A(y, x)$ is a sum over sequences of intermediate computational
basis states $z_1, \dots, z_{T-1}$, in which each factor is an entry of a single gate; for $T = 1$ it is the entry
$\langle y | U_1 | x\rangle$, and for $T = 0$ it is $1$ if $x = y$ and $0$ otherwise. Taking $\psi = |x\rangle$ gives
$\langle y | U | x\rangle = A(y, x)$.

For circuits over a fixed finite gate set with efficiently computable entries, evaluating this sum term by term
is the argument behind
[BQP is contained in PSPACE](bounded-error-quantum-polynomial-time-bqp/bqp-subset-pspace.md); the encoding and
precision accounting belong to that page.

## Remarks

The source states the expansion for unitary gates, each acting on at most two of the $N$ qubits; a gate on one qubit is
a gate on two qubits that acts as the identity on one of them. Applying a gate to a state is
[applying a 2-local gate to a state](../structural-complexity/time-and-space-classes/time-and-space-complexity-classes/part-01/apply-gate.md).

## Sources

- S. Aaronson, MIT 6.845 Quantum Complexity Theory, Lecture 4 (scribe notes), Fall 2010, §2.4. <https://old.ocw.mit.edu/courses/electrical-engineering-and-computer-science/6-845-quantum-complexity-theory-fall-2010/lecture-notes/MIT6_845F10_lec04.pdf>
