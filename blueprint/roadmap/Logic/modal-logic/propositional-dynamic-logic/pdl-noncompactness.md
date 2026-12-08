# Noncompactness of propositional dynamic logic

Let $a$ be an atomic program and $p$ a propositional atom. Put $\delta_0=p$ and
$\delta_{n+1}=\langle a\rangle\delta_n$. The set

$$
\{\langle a^*\rangle p\} \cup \{\neg\delta_n : n \in \mathbb{N}\}
$$

is finitely satisfiable but not satisfiable, where satisfiability of a set means truth of all
its formulas at one common world of a standard PDL model. An $a^*$-successor witnessing $p$
is reached in some finite number $n$ of $a$-steps (including zero), contradicting
$\neg\delta_n$. For a finite subset, take a finite directed $a$-path longer than every
forbidden length, make $p$ true only at its last vertex, and evaluate at the first vertex.

## Expansion

Statement prerequisites:

- [Possibility in PDL](propositional-dynamic-logic-pdl/dia.md)
- [PDL model](propositional-dynamic-logic-pdl/model.md)
- [Satisfaction of PDL formulas](propositional-dynamic-logic-pdl/sat.md)

Proof prerequisites:

- [Relation denoted by a PDL program](propositional-dynamic-logic-pdl/prog-rel.md)

## Sources

- Cornell CS 6861, [Handout B, *Propositional Dynamic Logic*](https://www.cs.cornell.edu/courses/cs6861/2024sp/Handouts/PDL.pdf), April 6, 2024, §3.1, equation (1), p. 6.
- D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000, §5.6, equation (5.6.1), p. 181.
