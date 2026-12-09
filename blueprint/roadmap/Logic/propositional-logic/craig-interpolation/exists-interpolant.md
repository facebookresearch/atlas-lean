# Craig interpolation, semantic form

Let $A$ and $B$ be propositions such that every
Boolean valuation $v$ with $v(\bot)$ false that makes $A$ true also makes $B$ true. Then there is
a proposition $I$ whose atoms all lie among the atoms common to $A$ and $B$ together with $\bot$,
such that every valuation $v$ with $v(\bot)$ false that makes $A$ true makes $I$ true, and every
valuation $v$ with $v(\bot)$ false that makes $I$ true makes $B$ true.

## Remarks

The interpolant $I$ is chosen for the two formulas before the quantification over valuations. The vocabulary constraint allows falsum as well as the ordinary atoms common to both inputs. The assertion is about formulas and gives no bound on the size of the interpolant.

See [Truth after atom elimination](eval-bool-elim-atoms.md).

[Formal statement](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Interpolation.lean#L225-L243).

## Sources

- H. B. Enderton, [*A Mathematical Introduction to Logic*](https://sistemas.fciencias.unam.mx/~lokylog/images/Notas/la_aldea_de_la_logica/Libros_notas_varios/L_03_ENDERTON_A%20Mathematical%20Introduction%20to%20Logic,%20Second%202Ed.pdf), second edition (2001), §1.5, Exercises 10–11, p. 53. Exercise 10 adjoins truth constants for eliminating a sentence symbol; Exercise 11 asks for semantic interpolation.
