# Numbering the auxiliary variables of a pattern

Use variables indexed by natural numbers. For a one-symbol Downward Algebra expression $e$, distinct output indices $x,y$ and counter $c>\max(x,y)$, build a pattern and return the next unused index. To reserve $j$ names take the current counter through its next $j-1$ successors and advance it by $j$. Process children from left to right, passing the returned counter to the next child.

- For $R$ reserve $p$ and emit the triple $(x,p,y)$.
- For union, translate both children with outputs $x,y$ and take their UNION.
- For composition reserve $z$, translate the left child with $x,z$ and the right with $z,y$, and take their AND.
- For difference reserve $u,v,w$, translate both children with $x,y$ to get $P,Q$, and emit

$$
(P\ \mathrm{OPT}\ (Q\ \mathrm{AND}\ (u,v,w)))\ \mathrm{FILTER}\ \neg\mathrm{bound}(u).
$$

If $a,b,d$ are the numbers of leaves, compositions and differences, the returned counter is $c'=c+a+b+3d$. All variables except the outputs have indices in $[c,c')$. On every RDF graph $G$, every solution binds both outputs and the set of output pairs is $e(J_G)$, with $J_G$ the subject–object relation.

## Depends on

- [The one-symbol Downward Algebra](downward-algebra.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Set semantics of SPARQL patterns](pattern-semantics.md)
- [The subject–object relation](subject-object-relation.md)
- [Two-variable representation](two-variable-representation.md)

## Proof depends on

- [Removing compatible matches with a negated bound test](minus-negated-bound.md)

## Expansion

Prove the counter formula and the two representation clauses together. In a difference, rule out an accidental match on a predicate variable; in a composition, check that the only shared variable is the reserved intermediate one.

## Sources

Derived here. For the logical translation see Xiaowang Zhang, Jan Van den Bussche and François Picalausa, *On the Satisfiability Problem for SPARQL Patterns*, doi:10.1613/jair.5028, §4.2, Lemma 17. The counter convention is local to this construction.
