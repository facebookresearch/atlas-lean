# Faithful assignments for SHACL shapes

Let $M$ be a SHACL document (a set of named shapes with targets and constraints), and $G$ a data graph. The nodes under consideration are those in $G$ together with the nodes explicitly named by node targets in $M$. An assignment $\sigma$ associates to each such node $a$ a set of signed shape names from $M$, never containing both $s$ and $\neg s$. It is **total** if it contains one sign for every node and every shape.

The assignment is **faithful** for $G,M$ if, for every node $a$ and shape $s$ with constraint $d$:

1. $s\in\sigma(a)$ exactly when $d$ evaluates to true at $a$ in $G$ under $\sigma$, and $\neg s\in\sigma(a)$ exactly when $d$ evaluates to false. Neither sign is assigned when the evaluation is undefined.
2. If $a$ is selected by the target of $s$ in $G$, then $s\in\sigma(a)$.

Faithfulness itself does not require totality.

## Depends on

- [Three-valued evaluation of SHACL constraints under an assignment](three-valued-constraint-evaluation.md)
- [RDF properties and the target and constraint vocabulary](scl-feature-fragments.md)

## Proof depends on

None; these are definitions.

## Expansion

The constraint-evaluation prerequisite uses the 2018 abstract grammar. Record separately the remaining concrete SHACL evaluation clauses, including filters, used in the 2022 setting.

## Sources

- J. Corman, J. L. Reutter and O. Savković, [*Semantics and Validation of Recursive SHACL*](https://jreutter.ing.uc.cl/SHACL_18.pdf), *ISWC 2018*, pp. 318–336, §3.2, Definitions 1–2 and Table 1 (three-valued evaluation under an assignment), cited as [11] by Pareti, Konstantinidis and Mogavero.
- P. Pareti, G. Konstantinidis and F. Mogavero, [*Satisfiability and containment of recursive SHACL*](https://doi.org/10.1016/j.websem.2022.100721), *Journal of Web Semantics* 74 (2022), 100721. [arXiv:2108.13063v2](https://arxiv.org/pdf/2108.13063v2), §3.1 (shapes and nodes), §3.2, Definitions 1–4 (assignments, totality, faithfulness and validity).
