# Grohe's characterization of tractable classes of conjunctive queries

A core of a conjunctive query $q(\bar x)$ is a query $q'(\bar x)$ whose atoms form a subset of those of $q$, such
that some homomorphism that is the identity on constants maps $q$ to $q'$ fixing $\bar x$ and no query on a proper
subset of the atoms of $q'$ receives such a homomorphism from $q'$; a core of $q$ is equivalent to $q$ and unique up
to renaming of variables. Constants must stay fixed: otherwise $R(a), R(b)$ with constants $a \ne b$ would have the
inequivalent core $R(a)$.

Assume $\mathrm{FPT} \ne \mathrm{W}[1]$. Let $\mathcal C$ be a recursively enumerable class of Boolean conjunctive
queries over relation names of bounded arity, and let $\mathcal C_{\mathrm{core}}$ be the class of cores of the
queries in $\mathcal C$. The following are equivalent:

1. $\mathcal C$-Evaluation (given $q \in \mathcal C$ and a database $D$, decide $D \models q$) is solvable in
   polynomial time;
2. $\mathcal C$-Evaluation, parameterized by the size of $q$, is fixed-parameter tractable;
3. $\mathcal C_{\mathrm{core}}$ has bounded treewidth.

## Depends on

- [Treewidth of a conjunctive query](treewidth-of-a-conjunctive-query.md)
- [Minimizations and cores of conjunctive queries](../conjunctive-queries/cores-and-minimization/minimizations-and-cores-of-conjunctive-queries.md)
- [Fixed-parameter tractable problems](../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt.md)
- [The level $\mathrm{W}(t)$ of the W-hierarchy](../../../TheoryOfComputation/complexity-classes/parameterized-complexity/wlevel.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Conjunctive queries whose core has bounded generalized hypertreewidth](cqs-whose-core-has-bounded-ghw-are-tractable.md)
- [Bounded arity makes treewidth and generalized hypertreewidth equivalent for Boolean queries](bounded-arity-treewidth-and-generalized-hypertreewidth.md)
- [Evaluation is $\mathrm{W}\lbrack 1\rbrack$-hard for classes of conjunctive queries whose cores have unbounded treewidth](cq-classes-whose-cores-have-unbounded-treewidth-are-w1-hard.md)
- [FPT is closed under FPT-reductions](../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt-is-closed-under-fpt-reductions.md)
- [Parameterized complexity: FPT and $\mathrm{W}\lbrack 1\rbrack$-completeness of Clique](../../../TheoryOfComputation/complexity-classes/parameterized-complexity/parameterized-clique-w1-complete.md)

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Theorem 23.2 and the outline of its proof (pp. 193–198).
- M. Grohe, "The complexity of homomorphism and constraint satisfaction problems seen from the other side", *Journal of the ACM* 54(1), Article 1, 2007; read in the author's copy dated 8 September 2006, archived at <https://web.archive.org/web/20070621145327/http://www2.informatik.hu-berlin.de/~grohe/pub/gro07.pdf>, Theorem 1 and Corollary 21 (numbering of the author's copy).
