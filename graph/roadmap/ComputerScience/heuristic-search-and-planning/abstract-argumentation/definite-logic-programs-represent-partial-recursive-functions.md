# Definite logic programs represent partial recursive functions

Computed answers of definite logic programs can represent every partial recursive function.

**Theorem.** Let $f:\mathbb N^n\rightharpoonup\mathbb N$ be a partial recursive function. There are a definite logic program $P_f$ and an $(n+1)$-ary predicate symbol $p_f$ such that every computed answer to

$$
P_f\cup\{\leftarrow p_f(s^{k_1}(0),\ldots,s^{k_n}(0),x)\}
$$

has the form $x=s^k(0)$, and, for all $k_1,\ldots,k_n,k\in\mathbb N$,

$$
f(k_1,\ldots,k_n)=k
\quad\Longleftrightarrow\quad
x=s^k(0)\text{ is a computed answer to that query}.
$$

Here $s^k(0)$ is the numeral obtained by applying the successor symbol $k$ times to $0$.

## Depends on

- [Independence of the selection rule in SLD resolution](../../programming-language-semantics/effects-modules-and-logic-programming/sld-resolution.md)
- [Halting is undecidable](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Proof depends on

- [Independence of the selection rule in SLD resolution](../../programming-language-semantics/effects-modules-and-logic-programming/sld-resolution.md)

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), proof of Lemma 51, p. 345, which states this representation and cites J. W. Lloyd, *Foundations of Logic Programming*, 2nd ed., Springer, 1987, Theorem 9.6.
