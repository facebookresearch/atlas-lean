# Circuit classes with a wire bound for learning

For a circuit class $C$ and size bound $s:\mathbb N\to\mathbb N$, write $C_n[s(n)]$ for the Boolean functions on $n$ bits represented by single-output circuits of type $C$ with at most $s(n)$ wires. Write $C[s]$ for the sequence of these classes. Size counts incoming connections, not gates. A circuit description specifies the types of the gates and the endpoints of the wires by binary indices.

The **typical** classes of Oliveira and Santhanam are:

- $\mathsf{AC}^0$, with constant depth and unbounded fan-in AND and OR, and negations; $\mathsf{AC}^0[p]$, allowing also gates testing divisibility of the number of ones by a fixed prime $p$; and $\mathsf{ACC}^0$, allowing a fixed composite modulus instead;
- $\mathsf{TC}^0$, with constant depth and unweighted majority gates in addition to the unbounded fan-in AND and OR gates and negations;
- $\mathsf{NC}^1$, with AND and OR gates of fan-in at most two and NOT gates, and depth at most $\log_2 s(n)$, taking $s(n)>0$ in this case;
- Boolean formulas, which do not share subformulas, and general Boolean circuits, which may share them, both over binary AND and OR and unary NOT.

Depth bounds for constant-depth families and the modulus for modular families are fixed across input lengths. The size parameter here is explicit even for classes usually defined with a polynomial size bound.

## Depends on

- [Gates of a flat Boolean circuit](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/acgate.md)
- [Well-formed flat circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Evaluation of a flat Boolean circuit](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)
- [Depth of a flat Boolean circuit](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-depth.md)
- [Wire count of a flat circuit](../../../../TheoryOfComputation/circuit-complexity/shannon-s-circuit-size-lower-bound/wire-count.md)
- [Circuits of fan-in at most two](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-fan-in-le-two.md)
- [The majority language](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/majority-dec.md)
- [Boolean formula](../../../../TheoryOfComputation/circuit-complexity/boolean-circuits/boolean-formulas-substitution-depth-and-size/boolean-formula.md)
- [Boolean gates](../../../../TheoryOfComputation/circuit-complexity/boolean-circuits/boolean-gate.md)

## Proof depends on

None.

## Sources

- I. C. Oliveira and R. Santhanam, [*Conspiracies Between Learning Algorithms, Circuit Lower Bounds, and Pseudorandomness*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol079-ccc2017/LIPIcs.CCC.2017.18/LIPIcs.CCC.2017.18.pdf), CCC 2017, LIPIcs 79, article 18, §1, pp. 18:2–3 (gate types and fixed moduli), §2.1, pp. 18:14–15 (classes, wires and depth), and the proof of Lemma 20, p. 18:18 (encoding).
- M. Kearns and L. Valiant, [*Cryptographic Limitations on Learning Boolean Formulae and Finite Automata*](https://www.cis.upenn.edu/~mkearns/papers/cryptojacm.pdf), Journal of the ACM 41(1), 1994, §2.3, p. 74 (the AND, OR and NOT basis of fan-in two for $\mathsf{NC}^1$; Oliveira and Santhanam do not name a basis).
- S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), Foundations and Trends in Theoretical Computer Science 7, December 2012 version, §7.4.3, Definition 7.26, p. 236, and p. 296 (fan-in and modular tests only, not the size measure).
