# Two-variable representation of a Downward Algebra expression

Let $e$ be a Downward Algebra expression, $P$ a SPARQL pattern, and $?x,?y$
distinct output variables. Write $J_G$ for the subject–object relation of an RDF
graph $G$. The specification for $P$ to represent $e$ has two clauses:

1. Every solution of $P$ on **every** RDF graph binds both $?x$ and $?y$.
2. For each graph $G$ in the specified class, the set of output pairs satisfies

    $$
    \{(\mu(?x),\mu(?y))\mid \mu\in[\![P]\!]_G\}=e(J_G).
    $$

The class in the second clause is either all graphs, graphs for which $J_G$
has at least two active values, or graphs for which both of two prescribed
distinct IRIs belong to the active domain of $J_G$. Other variables may also be
bound.

## Depends on

- [RDF graphs](rdf-graphs.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Set semantics of SPARQL patterns](pattern-semantics.md)
- [The one-symbol Downward Algebra](downward-algebra.md)
- [The subject–object relation of an RDF graph](subject-object-relation.md)
- [Active domain of a set of tuples](../../relational-algebra/adom.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.2, pp. 415–416 (the two clauses of Lemma 17), and §§4.3–4.4, pp. 416–417 (restrictions on the second clause).
