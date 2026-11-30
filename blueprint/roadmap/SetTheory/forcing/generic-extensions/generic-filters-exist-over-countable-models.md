# Generic filters exist over countable models

Let $M$ be a countable transitive model of ZFC (a ground model), let $(P, \le, 1_P) \in M$ be a
forcing notion, and let $p \in P$. Then there is an $M$-generic filter $G$ on $P$ with $p \in G$.

Only the countability of $M$ is used: enumerate the dense subsets of $P$ that belong to $M$ as
$(D_n)_{n < \omega}$, choose $p = p_0 \ge p_1 \ge p_2 \ge \cdots$ with $p_{n+1} \in D_n$, and let
$G = \{q \in P : \exists n\ p_n \le q\}$. The filter $G$ need not belong to $M$.

## Depends on

- [Forcing notions and generic filters](generic-filter.md)
- [Relativization and transitive models of set theory](../../axiomatic-set-theory/transitive-models-and-absoluteness/relativization-and-transitive-models.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 9, Theorem 54 and its proof,
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
