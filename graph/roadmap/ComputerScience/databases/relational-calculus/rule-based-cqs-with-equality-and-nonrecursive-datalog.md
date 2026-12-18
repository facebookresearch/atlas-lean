# Rule-based conjunctive queries with equality, unions of conjunctive queries and nonrecursive Datalog

Fix a database schema $\mathbf{R}$ together with disjoint countably infinite sets $\mathbf{var}$ of variables and $\mathbf{dom}$ of constants. A free tuple of arity $k \ge 0$ is an ordered $k$-tuple of terms in $\mathbf{var} \cup \mathbf{dom}$. A valuation $\nu$ on a finite set $V \subseteq \mathbf{var}$ is a map $V \to \mathbf{dom}$, extended by the identity on $\mathbf{dom}$ and componentwise to free tuples.

A rule-based conjunctive query (without equality) over $\mathbf{R}$ is a rule

$$\mathrm{ans}(u) \leftarrow R_1(u_1), \dots, R_n(u_n)$$

where $n \ge 0$, $R_1, \dots, R_n \in \mathbf{R}$, $\mathrm{ans} \notin \mathbf{R}$ is a head relation name of fixed arity matching $u$, each $u_i$ is a free tuple of arity $\mathrm{arity}(R_i)$, and the rule is range restricted: every variable occurring in the head tuple $u$ occurs in at least one body tuple $u_i$. On a finite instance $I$ over $\mathbf{R}$, the answer is $q(I) = \{\nu(u) \mid \nu : \mathrm{var}(q) \to \mathbf{dom},\, \nu(u_i) \in I(R_i) \text{ for all } 1 \le i \le n\}$ (when $n = 0$, range restriction forces $u$ to contain only constants and $q(I) = \{u\}$).

A rule-based conjunctive query with equality over $\mathbf{R}$ extends the body of such a rule by finitely many equality atoms $e = e'$ with $e, e' \in \mathbf{var} \cup \mathbf{dom}$. A valuation $\nu$ satisfies the body in $I$ when $\nu(u_i) \in I(R_i)$ for every relational body atom and $\nu(e) = \nu(e')$ for every equality atom. Range restriction requires that every variable occurring in the rule (in the head or in the body) be related, under the reflexive, symmetric and transitive closure of the body's equality atoms, to a constant or to a variable occurring in a relational body atom $R_i(u_i)$.

A conjunctive query program over $\mathbf{R}$ (with or without equality) is a finite sequence of rules $S_1(u_1) \leftarrow \mathrm{body}_1, \dots, S_m(u_m) \leftarrow \mathrm{body}_m$ ($m \ge 1$) such that the head relation names $S_1, \dots, S_m$ are pairwise distinct and not in $\mathbf{R}$, and each $\mathrm{body}_i$ uses only relation names from $\mathbf{R} \cup \{S_1, \dots, S_{i-1}\}$. Given a finite instance $I$ over $\mathbf{R}$, the program defines $[P(I)](S_i)$ sequentially by evaluating the $i$-th rule on $I$ extended with $[P(I)](S_1), \dots, [P(I)](S_{i-1})$, with single-relation output $[P(I)](S_m)$.

A union of rule-based conjunctive queries (with or without equality) over $\mathbf{R}$ is a finite nonempty set of range-restricted rules (with or without equality) that share a single head relation name $\mathrm{ans}$ of fixed arity; its answer on $I$ is the union of the answers of its rules on $I$.

A nonrecursive Datalog program (nr-datalog program, with or without equality) over $\mathbf{R}$ is a finite nonempty set of range-restricted rules whose head relation names are not in $\mathbf{R}$ (multiple rules may share a head relation name) admitting an ordering $r_1, \dots, r_m$ of the rules such that the head relation name of $r_i$ does not occur in the body of $r_j$ whenever $j \le i$. On a finite instance $I$ over $\mathbf{R}$, each rule is evaluated in that order, taking the union of the outputs of all rules with the same head relation name; choosing one designated intensional target relation defines a single-relation query. An nr-datalog program is in single-head normal form when all of its rules share the same head relation name (that is, it is a union of rule-based conjunctive queries).

## Depends on

- [Answers of a conjunctive query](../conjunctive-queries-and-join-processing/conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Query](../conjunctive-queries-and-join-processing/conjunctive-queries/query.md)
- [Range restriction](../conjunctive-queries-and-join-processing/conjunctive-queries/safe.md)
- [Canon DB](../conjunctive-queries-and-join-processing/conjunctive-queries/canon-db-2.md)
- [Datalog programs and the immediate consequence operator](../datalog/datalog-programs-and-the-immediate-consequence-operator.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>), Section 4.2 Definition 4.2.1 (p. 41) and equality extension (pp. 47-48), Section 4.3 (pp. 48-49), Section 4.5 (pp. 62-63), and Exercise 4.24 (p. 68).
