# Iosif–Rogalewicz–Simáček decidability of bounded tree-width separation logic

Entailment between symbolic heaps over systems of inductive definitions is decidable when the systems satisfy the progress, connectivity and establishment conditions of Iosif, Rogalewicz and Simáček, because all heaps defined by such systems have bounded tree-width.

**Theorem (Iosif, Rogalewicz and Simáček, 2013).** Consider separation logic over heaps whose cells carry $k$ selector fields, with symbolic heaps $\exists \bar z.\ \Pi \wedge \Sigma$, where $\Pi$ is a conjunction of equalities and disequalities between variables and $\mathrm{nil}$ and $\Sigma$ is a separating conjunction of points-to atoms $x \mapsto (y_1, \dots, y_k)$ and predicate atoms $P(x_1, \dots, x_n)$, and with predicates defined by a finite system of rules $P(x_1, \dots, x_n) \leftarrow \exists \bar z.\ \Pi \wedge \Sigma$. Following Iosif, Rogalewicz and Simáček (Section 3.1, Definitions 4–5), suppose the system is (i) *progressing*: the body of every rule for $P$ contains exactly one points-to atom, and its source is the first parameter $x_1$ of $P$ (the variable the rule allocates); (ii) *connected*: for every predicate atom $Q(u_1, \dots, u_m)$ in the body of a rule whose points-to atom is $x_1 \mapsto (y_1, \dots, y_k)$, the first argument $u_1$ of $Q$, which is the variable allocated by the rules of $Q$, is equal, through the equalities of the rule, to one of the selector values $y_1, \dots, y_k$; and (iii) *established*: every existentially quantified variable of a rule is allocated in every model of the rule's unfolding, where allocation is defined inductively over the rules (a variable is allocated if it is the source of the rule's points-to atom, equals an allocated variable, or is passed as first argument to a predicate atom). Then for every symbolic heap $\varphi$ over such a system $\mathcal P$, every heap that is a model of $\varphi$ has tree-width bounded by a constant computable from $\mathcal P$ and $\varphi$ (in particular, models of any single predicate atom $P(x_1, \dots, x_n)$ have tree-width bounded by a constant depending only on $\mathcal P$, whereas an arbitrary top-level separating conjunction of points-to atoms contributes at most the number of top-level variables of $\varphi$), and the entailment problem — whether every model of a symbolic heap $\varphi$ is a model of a symbolic heap $\psi$ over the same system $\mathcal P$ — is decidable.

## Expansion

Unfolding each predicate atom of $\varphi$ along a model produces a forest of derivation trees whose nodes are rule instances. For each predicate unfolding, taking as bag of a node the variables of its rule instance together with the top-level free/dangling parameters propagated through equalities gives a tree decomposition of that subheap: connectivity ensures that every pointer edge joins variables appearing in a common or parent–child rule instance, establishment ensures that every existentially quantified location in the unfolding is allocated (preventing arbitrarily connected unallocated existential locations), and propagating parameters along the derivation tree maintains the running-intersection property for shared parameters and top-level free/dangling variables. Attaching a root bag containing all top-level variables and points-to atoms of $\varphi$ yields a tree decomposition of the entire heap of width bounded by a constant computable from $\mathcal P$ and $\varphi$ (for a single predicate atom, depending only on the rule sizes of $\mathcal P$). Satisfaction of $\varphi$ and $\psi$ over $\mathcal P$ is expressible in monadic second-order logic over heap graphs, so entailment reduces to validity of an MSO implication over graphs of tree-width at most that bound, which is decidable by Courcelle's theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- Symbolic heaps with inductive predicate systems and the progress, connectivity and establishment conditions
- Translation of symbolic heaps over such systems into monadic second-order logic over heap graphs
- Decidability of the monadic second-order theory of graphs of bounded tree-width (Courcelle)

## Depends on

- [Entailment of list-segment symbolic heaps is decidable](symbolic-heaps-and-bi-abduction/entailment-of-list-segment-symbolic-heaps-is-decidable.md)

## Proof depends on

- [Tree-width at most $k$](../../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)

## Sources

- R. Iosif, A. Rogalewicz and J. Simáček, "The tree width of separation logic with recursive definitions", in *Automated Deduction (CADE-24)*, Lecture Notes in Computer Science 7898, Springer (2013), 21–38, [doi:10.1007/978-3-642-38574-2_2](https://doi.org/10.1007/978-3-642-38574-2_2) (Section 3.1, Definitions 4–5, and the main decidability theorem).
