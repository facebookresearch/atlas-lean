# Regularity of a value’s preimage is undecidable

Fix an integer $k\ge 2$. Theorem H allows a set of term values $S\supseteq\mathbb N_0$ and a target $q\in S$. The problem is undecidable already for the following inputs: an integer $q\in\mathbb N_0$ and a linear representation of a $k$-regular sequence $f$ with nonnegative terms, given by a row vector, a column vector and $k$ digit matrices, all over $\mathbb Z$. The question is whether the language

$$
\{(n)_k:n\in\mathbb N_0,\ f(n)=q\}
$$

is regular, that is, recognized by a deterministic finite automaton. The standard expansion $(n)_k$ is read most significant digit first, has no leading zeros, and is the empty word for $n=0$.

It suffices to take $q=0$. The Diophantine construction gives a sequence with nonnegative values and an integer linear representation whose zero language is nonregular exactly when the input polynomial has a solution over $\mathbb N_0$. Thus even for this fixed value, deciding regularity would decide Hilbert’s tenth problem.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by a Turing machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability in base $k$](../../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/is-base-recognizable.md)

## Proof depends on

- [Encoding a Diophantine solution as a nonregular zero language](diophantine-zero-language.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §4.1, Theorem H and its proof; §§1.2–1.4.
