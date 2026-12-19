# Weak learning of circuits with membership queries under the uniform distribution

Let $C$ be a Boolean circuit class and let $s,T:\mathbb N\to\mathbb N$ bound target size in wires and learning time, respectively. A weak learner for $C[s]$ in time $T$ is a single randomized oracle algorithm $A$ with the following guarantees for some fixed $c>0$ and all sufficiently large $n$.

- On unary input $1^n$ the algorithm may ask for $f(x)$ at adaptively chosen $x\in\{0,1\}^n$. It halts within $T(n)$ steps for every Boolean oracle $f$ on $n$ bits and every choice of its random bits.
- For each $f\in C_n[s(n)]$, with probability at least $1-1/n$ over those bits it outputs a description of a Boolean circuit $h$ on $n$ bits satisfying

    $$
    \Pr_{x\text{ uniform on }\{0,1\}^n}[h(x)\ne f(x)]\le \tfrac12-n^{-c}.
    $$

The hypothesis has no oracle access. It need not be in $C$ or satisfy the target wire bound. Failure to output a circuit counts as failure to learn. Random choices use independent fair bits, one step per bit.

## Depends on

- [Circuit classes with a wire bound for learning](wire-bounded-circuit-classes.md)
- [Randomized membership-query learner as a family of decision trees](../../../../TheoryOfComputation/circuit-complexity/learning-under-the-uniform-distribution/membership-query-learner.md)
- [Learning from uniform random examples](../../../../TheoryOfComputation/circuit-complexity/learning-under-the-uniform-distribution/learning-from-uniform-random-examples.md)
- [Adaptive oracle algorithms](../../../cryptography/security-games/oracle-algorithms/oracle-comp.md)
- [Worst-case running time](../../../cryptography/security-games/asymptotic-security/runs-in-time.md)
- [The law of the random tape](../../../cryptography/security-games/asymptotic-security/tape-law.md)

## Proof depends on

None.

## Sources

- S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), Foundations and Trends in Theoretical Computer Science 7, December 2012 version, §2.2.1–2.2.2, pp. 17–18 (independent coins and worst-case time).

- I. C. Oliveira and R. Santhanam, [*Conspiracies Between Learning Algorithms, Circuit Lower Bounds, and Pseudorandomness*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol079-ccc2017/LIPIcs.CCC.2017.18/LIPIcs.CCC.2017.18.pdf), CCC 2017, LIPIcs 79, article 18, §1, p. 18:2 (unrestricted hypotheses), §2.2, Definition 7 and the weak learner convention, pp. 18:15–16, and the proof of Lemma 22, p. 18:19 (missing hypothesis).
