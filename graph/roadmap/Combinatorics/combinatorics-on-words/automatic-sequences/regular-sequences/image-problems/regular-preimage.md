# Regularity of a value’s preimage is undecidable

Fix an integer $k\ge 2$ and a set of allowed term values $S\supseteq\mathbb N_0$. Given a finitely represented $k$-regular sequence $f$ over $S$ and a target $q\in S$, it is undecidable whether the language

$$
\{(n)_k:n\in\mathbb N_0,\ f(n)=q\}
$$

is regular, that is, recognized by a deterministic finite automaton. The standard expansion $(n)_k$ is read most significant digit first, has no leading zeros, and is the empty word for $n=0$.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by a Turing machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability in base $k$](../../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/is-base-recognizable.md)

## Proof depends on

- [Encoding a Diophantine solution as a nonregular zero language](diophantine-zero-language.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Remarks

Krenn and Shallit's proof (§4.1, Theorem H), paraphrased: subtracting $q$ turns a preimage of $q$ into a preimage of zero. Given an integer polynomial $p$ in $t$ variables, equation (4.1) adds two squares: the square of $p$ evaluated at the counts of the first $t$ nonzero digits, and the square of the difference of two further digit counts. The claim is that the zero language is nonregular exactly when $p$ has a nonnegative integer solution. A test for regularity would therefore decide Hilbert's tenth problem, even with the target fixed at zero.

## Expansion

Scope of the reduction (derived, not stated in the source): equation (4.1) yields a sequence with nonnegative values and an integer linear representation. Nonnegativity is a property of its terms, not a restriction on the signs of the matrix entries.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v2](https://arxiv.org/abs/2005.09507v2), §4.1, Theorem H, equation (4.1) and the following claim; §§1.2–1.4.
