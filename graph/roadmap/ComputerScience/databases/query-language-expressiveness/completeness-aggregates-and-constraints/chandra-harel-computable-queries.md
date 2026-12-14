# Chandra-Harel: computable queries and the completeness of QL

The programming language QL, which manipulates relations of unbounded arity by relational operations, assignment and while-loops on emptiness, expresses exactly the computable queries: the partial recursive database-to-relation maps that commute with isomorphisms.

**Theorem (Chandra and Harel, 1980).** Fix a database type $(a_1, \dots, a_m)$ and an output arity $k \ge 0$. A *database* is a finite structure $B = (D, R_1, \dots, R_m)$ with $D$ a nonempty finite set, possibly containing elements that occur in no $R_i$, and $R_i \subseteq D^{a_i}$. A *computable query* is a partial function $Q$ from databases to relations such that (i) $Q(B) \subseteq D^k$ whenever $Q(B)$ is defined, (ii) $Q$ is partial recursive with respect to a standard encoding of finite structures, and (iii) $Q$ is generic: for every isomorphism $h : B \to B'$, $Q(B')$ is defined iff $Q(B)$ is, and then $Q(B') = h(Q(B))$. QL is the language of Chandra and Harel: its variables hold relations over $D$ of arbitrary rank, the rank of a variable's value may change during execution, its terms are built from the input relations, the constant $E$ denoting the equality relation on all of $D$ (so every element of $D$ is accessible, not only those of the active domain) and the empty relation, by intersection, complement relative to $D^r$, and rank-changing and coordinate-permuting operations, and its programs are built from assignments by composition and loops **while** $Y = \emptyset$ **do** $P$.

Then for every computable query $Q$ there is a QL program $P$ such that, for every database $B$, $P$ halts on $B$ iff $Q(B)$ is defined, and in that case its output relation equals $Q(B)$; conversely, every QL program computes a computable query in this sense. Variants of QL whose relations range only over the active domain cannot have this property for databases with elements outside the active domain.

## Expansion

Soundness (every program is generic and partial recursive) is a structural induction, using that all operations commute with isomorphisms. For completeness, the program first handles the finitely many databases with $\lvert D \rvert = 1$ by a hard-coded case distinction, using emptiness tests to recognize which relations are nonempty and outputting the answer $\emptyset$ or $D^k$ or entering an infinite loop when $Q$ is undefined. For $\lvert D \rvert \ge 2$, it builds, by iterating rank-raising operations from $E$, the relation $O$ of all tuples of rank $\lvert D \rvert$ listing $D$ without repetition; each tuple of $O$ is an ordering. A generic program cannot fix one ordering, so it simulates a Turing machine for $Q$ on the encodings of $B$ under all orderings simultaneously, each configuration being stored in relations whose tuples begin with the ordering tuple, and the tape being stored in relations whose rank grows with the space used, which is possible because $\lvert D^r \rvert \ge 2^r$. By genericity the machine halts under one ordering iff it halts under all, and with the same decoded output, so the simulation halts uniformly or diverges uniformly, and the output is the decoded answer, projected away from the ordering coordinates.

Key unstated prerequisites needed before this node is ready for formalization:

- The syntax and semantics of QL, with the equality relation on the whole domain, dynamic rank and the emptiness-tested while-loop.
- Encodings of finite ordered structures as Turing machine inputs, and the simulation of a machine inside QL for all orderings in parallel.
- Genericity of all QL programs (invariance under isomorphisms of databases).

## Depends on

- [Relational algebra queries](../../relational-algebra/expr.md)
- [Query languages versus complexity classes (fixpoint and while queries)](../query-languages-versus-complexity-classes.md)

## Proof depends on

- [Relational algebra queries](../../relational-algebra/expr.md)
- [Query languages versus complexity classes (fixpoint and while queries)](../query-languages-versus-complexity-classes.md)

## Sources

- A. K. Chandra and D. Harel, "Computable queries for relational data bases", Journal of Computer and System Sciences 21(2) (1980), pp. 156–178, [doi:10.1016/0022-0000(80)90032-X](https://doi.org/10.1016/0022-0000%2880%2990032-X) (Section 3, definition of computable queries; Section 4, completeness theorem for QL).
