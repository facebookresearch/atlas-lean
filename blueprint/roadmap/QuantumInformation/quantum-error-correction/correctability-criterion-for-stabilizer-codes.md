# Correctability criterion for stabilizer codes

This page answers which sets of Pauli errors a stabilizer code can correct. The answer is phrased through the normalizer of the stabilizer group, with operators taken modulo global phases.

Let $S$ be an abelian subgroup of the $n$-qubit Pauli group $\mathcal{P}_n$ with $-I \notin S$, and let $C(S)$ be its joint $+1$ eigenspace. Here $\mathcal{P}_n$ is the group of $n$-fold tensor products of $I$, $X$, $Y$ and $Z$ with an overall factor $\pm 1$ or $\pm i$, and a Pauli error is an element of $\mathcal{P}_n$. Let $N(S)$ be the normalizer of $S$ in $\mathcal{P}_n$, which here equals its centralizer, and let $\langle iI \rangle S = \{ i^c s : c \in \{0,1,2,3\},\ s \in S \}$ be $S$ enlarged by global phases. For an operator $E$, $E^*$ is its adjoint (conjugate transpose). A set $\mathcal{E}$ of errors is correctable on $C(S)$ when one recovery operation returns every state of $C(S)$ to itself after any error in $\mathcal{E}$ acts on that state.

**Theorem.** For a set $\mathcal{E}$ of Pauli errors, $\mathcal{E}$ is correctable on $C(S)$ if and only if $E_a^* E_b \notin N(S) \setminus \langle iI \rangle S$ for all $E_a, E_b \in \mathcal{E}$.

Working modulo global phases is required: an element of $N(S)$ that differs from an element of $S$ only by a phase, such as $-I$, acts on $C(S)$ as a scalar and is not a logical error.

## Depends on

- [The Pauli group on $n$ qubits](stabilizer-formalism/pauli-group-on-n-qubits.md)
- [Stabilizer groups and stabilizer states](../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/stabilizer-groups-and-stabilizer-states.md)
- [Correctable errors on a quantum code](knill-laflamme-conditions/is-correctable.md)

## Proof depends on

- [The Knill–Laflamme conditions](knill-laflamme-conditions/is-correctable-iff-knill-laflamme.md)
- [Product of two Pauli operators](distance-of-a-quantum-code/conj-transpose-pauli-mul-pauli.md)
- [Dimension of a stabilizer code](stabilizer-codes/finrank-stabilizer-code.md)

## Sources

- D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, Caltech, 1997; arXiv:quant-ph/9705052, Section 3.2 (correctable errors). <https://arxiv.org/abs/quant-ph/9705052>
