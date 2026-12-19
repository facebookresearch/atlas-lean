# Counting Boolean functions by circuit wire count

Fix a typical circuit class $C$ and a size bound $s:\mathbb N\to\mathbb N$ with $s(n)\ge n$. For all sufficiently large $n$, the number of distinct Boolean functions on $n$ bits computed by $C$-circuits with at most $s(n)$ wires satisfies

$$
|C_n[s(n)]|\le 2^{50s(n)\log_2 s(n)}.
$$

## Depends on

- [Circuit classes with a wire bound for learning](wire-bounded-circuit-classes.md)

## Proof depends on

None.

## Sources

- I. C. Oliveira and R. Santhanam, [*Conspiracies Between Learning Algorithms, Circuit Lower Bounds, and Pseudorandomness*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol079-ccc2017/LIPIcs.CCC.2017.18/LIPIcs.CCC.2017.18.pdf), CCC 2017, LIPIcs 79, article 18, §2.1, p. 18:14 (size and asymptotic conventions), and §3.1, Lemma 20 and proof, p. 18:18 (description count).
