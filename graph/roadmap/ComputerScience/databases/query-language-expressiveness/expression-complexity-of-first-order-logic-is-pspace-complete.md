# The expression complexity of first-order logic is PSPACE-complete

**Theorem (Libkin, Corollary 6.17).** For first-order logic on finite structures:

- for every finite structure $\mathcal A$, the language $\{\mathrm{enc}(\Phi) \mid \mathcal A \models \Phi\}$
  of first-order sentences true in $\mathcal A$ is in PSPACE;
- there is a finite structure $\mathcal A_0$ for which this language is PSPACE-hard: every problem in PSPACE
  reduces to it by a polynomial-time many-one reduction. One such structure has universe $\{0, 1\}$ and a
  single unary relation holding $1$.

So the [expression complexity](data-expression-and-combined-complexity.md) of first-order logic is
PSPACE-complete. In the database setting, the expression complexity of relational calculus queries without
constants is PSPACE-complete as well (Abiteboul, Hull and Vianu, Exercise 17.28).

## Remarks

The source's claims beyond the statement above. Libkin notes that for most logics in the book the
expression and combined complexity coincide, but that this need not hold in general (Section 6.5, p. 99).
Libkin obtains the corollary from Theorem 6.16, whose hardness proof uses one fixed structure
(p. 99); see
[first-order query evaluation is PSPACE-complete in combined complexity](first-order-query-evaluation-is-pspace-complete.md).
Arenas et al. obtain hardness with the fixed database $\{\mathrm{Zero}(0), \mathrm{One}(1)\}$, whose fact
$\mathrm{Zero}(0)$ only puts $0$ in the active domain (proof of Theorem 7.1 and its discussion, pp. 55–56);
the source is a preliminary version of a book.

## Depends on

- [Data, expression and combined complexity](data-expression-and-combined-complexity.md)
- [Logics on finite structures as query languages](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/logics-on-finite-structures-as-query-languages.md)
- [Relational calculus and domain independence](../relational-calculus/relational-calculus-and-domain-independence.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [First-order query evaluation is PSPACE-complete in combined complexity](first-order-query-evaluation-is-pspace-complete.md)
- [TQBF is PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/true-quantified-boolean-formulas/tqbf-pspace-complete.md)

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author's copy), Section 6.5, Theorem 6.16 with its proof and Corollary 6.17 (p. 99). <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>
- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, the reduction from QSAT in the proof of Theorem 7.1 and the discussion of its fixed two-atom database (pp. 55–56), and hardness under polynomial-time reductions in Appendix B (p. 612).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition), Section 2.2, completeness and reductions (pp. 18–19), Section 16.2 (p. 422), and Exercise 17.28 (p. 463). <http://webdam.inria.fr/Alice/pdfs/all.pdf>
