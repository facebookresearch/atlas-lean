# First-order query evaluation is PSPACE-complete in combined complexity

**Theorem (Libkin, Theorem 6.16).** For first-order logic on finite structures, the language of pairs
$(\mathrm{enc}(\mathcal A), \mathrm{enc}(\Phi))$ with $\mathcal A \models \Phi$, for finite structures
$\mathcal A$ and first-order sentences $\Phi$, is in PSPACE, and every problem in PSPACE reduces to it by a
polynomial-time many-one reduction. So the [combined complexity](data-expression-and-combined-complexity.md)
of first-order logic is PSPACE-complete.

## Remarks

The source's claims beyond the statement above. Arenas et al. state the same bound for first-order queries
over relational databases under the active-domain semantics, with constants: deciding, given a query $q$,
a database $D$ and a tuple $\bar a$ of constants, whether $\bar a \in q(D)$ is PSPACE-complete, and
hardness holds already for Boolean queries without constants (Theorem 7.1 with Lemma 7.2, pp. 53–55).
They carry out the proof for queries without constants and leave constants as an exercise (Exercise 1.7,
p. 87), and they note that the whole answer $q(D)$ can be computed in polynomial space (p. 55). The source
is a preliminary version of a book. The hardness proofs of both sources
use a database or structure of two elements that does not depend on the query, so the bound holds already
in expression complexity; see
[the expression complexity of first-order logic is PSPACE-complete](expression-complexity-of-first-order-logic-is-pspace-complete.md).
For a fixed query the problem is much easier; see
[first-order query evaluation is in logarithmic space in data complexity](first-order-query-evaluation-is-in-logspace-in-data-complexity.md).

## Depends on

- [Data, expression and combined complexity](data-expression-and-combined-complexity.md)
- [Relational calculus and domain independence](../relational-calculus/relational-calculus-and-domain-independence.md)
- [Logics on finite structures as query languages](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/logics-on-finite-structures-as-query-languages.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [TQBF is PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/true-quantified-boolean-formulas/tqbf-pspace-complete.md)

## Informally uses

- [Evaluating a first-order sentence of width k](evaluating-a-first-order-sentence-of-width-k.md)

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Theorem 7.1 with Lemma 7.2 and its proof (pp. 53–55), Exercise 1.7 (p. 87), and hardness under polynomial-time reductions in Appendix B (p. 612).
- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author's copy), Section 6.5, Theorem 6.16 with its proof (p. 99). <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>
