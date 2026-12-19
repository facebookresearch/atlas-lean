# Three-valued evaluation of SHACL constraints

Corman, Reutter and Savković define evaluation for their abstract constraint language at a node $v$ of a graph $G$. Given an assignment $\sigma$ of signed shape names to graph nodes, with no name assigned both signs at one node, a constraint takes one of the values $1$ (true), $0$ (false) and $1/2$ (unknown). No faithfulness assumption is made. Their inductive clauses are:

- The empty constraint has value $1$. An IRI constant has value $1$ if $v$ is that IRI, and $0$ otherwise.
- A reference to shape $s$ has value $1$ if $s\in\sigma(v)$, $0$ if $\neg s\in\sigma(v)$, and $1/2$ otherwise.
- Negation maps a value $z$ to $1-z$; conjunction takes the minimum of the two values.
- A path-equality test has value $1$ when the two property paths from $v$ have the same set of endpoints, and $0$ otherwise.
- For a positive integer $n$, a path $r$ and a constraint $C$, the test “at least $n$ $r$-successors satisfy $C$” has value $1$ when at least $n$ distinct endpoints have value $1$ for $C$. It has value $0$ when fewer than $n$ endpoints have a value other than $0$, and $1/2$ otherwise.

The 2018 abstract grammar does not specify every RDF filter. For the SHACL setting with explicitly targeted nodes, Pareti, Konstantinidis and Mogavero give the signed shape-reference and conjunction clauses again, along with examples of graph tests, in their Table 1.

## Depends on

- [Property paths and constraint constructors](scl-feature-fragments.md)
- [Strong Kleene truth values and connectives](../../sql-semantics-with-nulls-and-errors/sql-kleene-truth-values.md)

## Proof depends on

None; these are evaluation rules.

## Sources

- J. Corman, J. L. Reutter and O. Savković, [*Semantics and Validation of Recursive SHACL*](https://jreutter.ing.uc.cl/SHACL_18.pdf), *ISWC 2018*, pp. 318–336, §3.2, Definitions 1–2 and Table 1 (abstract grammar, assignments and inductive evaluation).
- P. Pareti, G. Konstantinidis and F. Mogavero, [*Satisfiability and containment of recursive SHACL*](https://doi.org/10.1016/j.websem.2022.100721), *Journal of Web Semantics* 74 (2022), 100721. [arXiv:2108.13063v2](https://arxiv.org/pdf/2108.13063v2#page=6), §§3.1–3.2 and Table 1 (assignment domain and selected evaluation clauses).
