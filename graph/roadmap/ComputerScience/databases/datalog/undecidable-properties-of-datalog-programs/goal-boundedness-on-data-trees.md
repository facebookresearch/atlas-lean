# Goal boundedness on data trees

Fix a class $\mathcal D$ of data-tree databases and a connected monadic Datalog program $P$ with a designated goal. A proof tree for a derived fact has the rule deriving that fact at its root and one child proof tree for each intensional atom used in its body. A rule using only extensional facts has no children. Height counts edges on a longest root-to-leaf path, so a one-rule proof tree has height zero.

Let $P^n(D)$ be the set of nodes whose goal fact has a proof tree of height at most $n$ in $D$, and let $P(D)$ be the full goal answer. The program is **bounded on its goal** over $\mathcal D$ if

$$
\exists n\in\mathbb N\;\;\forall D\in\mathcal D,\qquad P(D)=P^n(D).
$$

The bound may depend on $P$, but not on the input database. There is no requirement that every auxiliary predicate reach its final value in that many steps. In the terminology distinguishing program and query boundedness, it is the *query* consisting of the program and its goal that is bounded.

## Depends on

- [Connected monadic Datalog on data trees](connected-monadic-datalog-on-data-trees.md)
- [Boundedness of Datalog programs and queries](../boundedness-of-datalog-is-undecidable.md)
- [Datalog rules and the immediate consequence operator](../datalog-programs-and-the-immediate-consequence-operator.md)

## Proof depends on

None (definition).

## Expansion

Distinguish the proof of an individual goal fact from the uniform height bound over the entire input class. With iteration starting at the empty intensional instance, the stage corresponding to height $n$ is stage $n+1$: the one-rule proofs produce first-stage facts.

## Sources

- Filip Mazowiecki, Joanna Ochremiak and Adam Witkowski, [*Eliminating Recursion from Monadic Datalog Programs on Trees*](https://doi.org/10.1007/978-3-662-48057-1_31), MFCS 2015, pp. 394–406. [Extended version, arXiv:1505.02444v1](https://arxiv.org/abs/1505.02444v1), §2 (proof trees and the goal) and opening of §4, including footnote 4 (predicate boundedness).
