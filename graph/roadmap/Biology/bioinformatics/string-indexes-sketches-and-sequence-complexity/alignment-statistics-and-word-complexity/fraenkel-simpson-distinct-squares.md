# Fraenkel-Simpson bound on the number of distinct squares in a string

A string of length n contains at most 2n distinct squares, words of the form uu, because at each position at most two distinct squares can have their rightmost occurrence beginning there.

Let $s$ be a string of length $n$ over any alphabet. A square is a nonempty word of the form $uu$; let $\mathrm{sq}(s)$ be the number of distinct squares occurring as factors of $s$.

**Theorem (Fraenkel–Simpson, 1998).** Under the hypotheses above, at each position of $s$ at most two distinct squares have their rightmost occurrence starting there; consequently

$$
\mathrm{sq}(s)\le2n .
$$

The proof shows that if three distinct squares $uu$, $vv$, $zz$ with $\lvert u\rvert<\lvert v\rvert<\lvert z\rvert$ start at the same position, then $uu$ occurs again further to the right; the source treats both primitive and non-primitive roots, using periodicity arguments of Fine–Wilf type. Counting each distinct square at the start of its rightmost occurrence gives the bound.

## Depends on

None.

## Proof depends on

- [Periodicity lemma of Fine and Wilf](../../../../TheoryOfComputation/decision-procedures/word-equation-algorithms/systems-of-equations/fine-and-wilf-periodicity-lemma.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Squares, rightmost occurrences and primitive roots.
2. Three-squares lemma: at most two squares have rightmost occurrence at a position.
3. Counting yields at most 2n distinct squares.

## Sources

- [A. S. Fraenkel and J. Simpson, *How Many Squares Can a String Contain?*, Journal of Combinatorial Theory, Series A (1998)](https://doi.org/10.1006/jcta.1997.2843)
