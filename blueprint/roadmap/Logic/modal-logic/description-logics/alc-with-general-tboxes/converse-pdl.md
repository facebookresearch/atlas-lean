# Converse-PDL formulas, programs and satisfaction

Converse propositional dynamic logic (CPDL) uses the [PDL formula](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/formula.md) and [program](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/program.md) grammar with two kinds of literal program: an atomic program $a$ and its converse $a^{-}$. Composition, choice, iteration and tests are built from these literals as in PDL. In a [PDL model](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/model.md) the relation for $a^{-}$ is the inverse of that for $a$: $(x,y)\in R_{a^{-}}$ exactly when $(y,x)\in R_a$. The relations of compound programs and the truth of formulas follow the PDL recursion with this additional literal case. A formula is satisfiable when it holds at some world in some such model.

## Depends on

- [PDL formulas](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/formula.md)
- [PDL programs](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/program.md)
- [PDL model](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/model.md)
- [Relation denoted by a PDL program](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/prog-rel.md)
- [Satisfaction of PDL formulas](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/sat.md)

## Proof depends on

None.

## Sources

- K. Schild, “A correspondence theory for terminological logics: Preliminary report”, *IJCAI 1991*, pp. 466–471, <https://ijcai.org/proceedings/1991/0070.pdf>, §4, Theorem 2 and the converse relation (p. 468); the discussion preceding Proposition 4 restricts converse to atoms (p. 469).
- R. Goré and F. Widmann, “Optimal and Cut-Free Tableaux for Propositional Dynamic Logic with Converse”, *IJCAR 2010*, pp. 225–239, doi:10.1007/978-3-642-14203-1_20; read as arXiv:1002.0172v2, <https://arxiv.org/pdf/1002.0172v2>, §2, Definition 1 (p. 2). The source takes diamonds and some Boolean connectives as primitive; here they are expressed using the linked PDL syntax.
