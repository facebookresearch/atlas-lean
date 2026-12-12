# Connected monadic Datalog on data trees

A program is a finite set of Datalog rules over the data-tree signature with a designated unary goal. The extensional predicates are child $\downarrow$, proper descendant $\downarrow_+$, label equality $\sim$, and tests for individual letters. Only finitely many letters are named by a program. All intensional predicates are unary; nullary intensional predicates are excluded.

For each rule, form an undirected graph on **all** its variables, joining $x$ and $y$ for a body atom $x\downarrow y$ or $x\downarrow_+ y$. The rule is connected if every two variables are joined by a path in this graph. In particular, a test $x\sim y$ does not join the variables. The class $\mathsf{Datalog}(\downarrow,\downarrow_+)$ consists of the programs in which every rule is connected. In $\mathsf{Datalog}(\downarrow)$ the descendant axis is disallowed. The prefix $\mathsf{L}$ restricts either class to **linear** programs: each rule body contains at most one intensional atom.

On a database $D$, the answer $P(D)$ consists of the nodes at which the goal is derived by repeated rule application. A connected union of conjunctive queries (UCQ) uses only the goal as an intensional predicate and never uses it in a rule body. The notations $\mathsf{UCQ}(\downarrow)$ and $\mathsf{UCQ}(\downarrow,\downarrow_+)$ record which axes are allowed. Containment means inclusion of the answers on every database of the class; equivalence means equality of those answers.

## Depends on

- [Data trees for monadic Datalog](data-trees-for-monadic-datalog.md)
- [Datalog rules and the immediate consequence operator](../datalog-programs-and-the-immediate-consequence-operator.md)
- [Answers of a conjunctive query](../../conjunctive-queries/answers-of-a-conjunctive-query.md)

## Proof depends on

None (definition).

## Expansion

Separate the rule syntax and its variable graph from the linear and child-only restrictions; the label-equality test remains available under both restrictions.

## Sources

- Filip Mazowiecki, Joanna Ochremiak and Adam Witkowski, [*Eliminating Recursion from Monadic Datalog Programs on Trees*](https://doi.org/10.1007/978-3-662-48057-1_31), MFCS 2015, pp. 394–406. [Extended version, arXiv:1505.02444v1](https://arxiv.org/abs/1505.02444v1), §2, including footnote 1 and the paragraphs following Example 3.
