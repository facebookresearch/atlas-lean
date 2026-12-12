# Undecidability of SK convertibility

There is no algorithm that, on every pair of closed SK terms $s,t$, halts and answers yes exactly when $s =_{\rm SK} t$. The input terms may be arbitrary finite application trees over $\mathsf S$ and $\mathsf K$; neither is required to have a normal form.

## Depends on

- [Convertibility of closed SK terms](sk-convertibility.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

Representability of recursive functions and diagonalization in combinatory logic (the survey below, §5.1).

## Expansion

Add two proof-prerequisite pages: one for representability of recursive functions by combinators, and one for the diagonal argument for undecidability of equality of combinatory terms (§5.1 of the cited survey). Link both under `Proof depends on`.

## Sources

- Sandro Stucki and Paolo G. Giarrusso, [“A Theory of Higher-Order Subtyping with Type Intervals”](https://doi.org/10.1145/3473574), *Proc. ACM Program. Lang.* 5 (ICFP), article 69 (2021), §6, p. 69:24, the undecidable problem used as input to the reduction.
- Simon Castellan, Pierre Clairambault and Peter Dybjer, [“Undecidability of Equality in the Free Locally Cartesian Closed Category”](https://doi.org/10.4230/LIPIcs.TLCA.2015.138), TLCA 2015, §2, p. 140, proof of Theorem 1 (closed combinatory terms).
- [“Combinatory Logic,”](https://plato.stanford.edu/archives/sum2013/entries/logic-combinatory/) *Stanford Encyclopedia of Philosophy*, Summer 2013, §5.1, final paragraphs on undecidability of equality.
