# Validity in separation logic with points-to, zero and successor is Π⁰₁-complete

Use the standard interpretation of $\mathrm{SL}_{\mathbb N}$, with natural numbers as addresses and values, the usual zero and successor, and heaps that are finite partial functions from $\mathbb N$ to $\mathbb N$. The intuitionistic points-to atom tests the contents of one cell without requiring that the heap consist only of that cell. The language has neither separating conjunction nor magic wand.

Fix an effective coding of formulas by natural numbers, with decidable well-formedness. Let $V$ be the set of codes of formulas $A$ for which $\sigma,h\models A$ for every assignment $\sigma$ and every finite heap $h$, including the empty heap. Malformed codes are not in $V$. Then $V$ is $\Pi^0_1$-complete under computable many-one reductions: $V$ belongs to $\Pi^0_1$, and for every $\Pi^0_1$ set $S\subseteq\mathbb N$ there is a total computable function $f:\mathbb N\to\mathbb N$ with $n\in S$ if and only if $f(n)\in V$.

## Proof sketch

For membership, code a heap by a finite list of distinct addresses and their stored values, and code an assignment by its values on the finitely many free variables of the input formula. Both code checks are decidable, and every heap and every relevant assignment have such codes. On well-formed inputs, a decidable predicate accepts a candidate pair of codes if the pair is malformed or the formula holds in the decoded assignment and heap. Validity is the universal quantification of this predicate over all pair codes, together with the decidable check that the input codes a formula.

For hardness, first use the $\Pi^0_1$-completeness of truth of arithmetic sentences with one leading universal quantifier and a bounded matrix. Then translate each such sentence $A$ to $A^{\square\circ}$. The translation is effective and preserves truth in the standard model exactly as validity over all finite heaps. These two reductions compose. In particular, validity is undecidable.

## Depends on

- [Separation logic with points-to, zero and successor](points-to-zero-successor-fragment.md)
- [The arithmetical class Πₙ](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Model checking for separation logic with points-to, zero and successor is decidable](points-to-successor-model-checking-is-decidable.md)
- [The heap-table translation preserves Π⁰₁ arithmetic truth](heap-table-translation-preserves-pi01-truth.md)
- [Truth of Π⁰₁ arithmetic sentences is Π⁰₁-complete](true-pi01-arithmetic-is-pi01-complete.md)

## Sources

- Sohei Ito and Makoto Tatsuta, *Encoding Peano Arithmetic in a Minimal Fragment of Separation Logic*, Logical Methods in Computer Science 22(2), Article 22, 2026, <https://doi.org/10.46298/lmcs-22(2:22)2026>. Section 3 gives the standard interpretation; Propositions 7.1 and 7.9 give hardness and membership; Theorem 7.10 states completeness.
