# Bag semantics of conjunctive queries

Fix a schema: a set of relation names, each with an arity $k \ge 0$. A conjunctive query $Q$ over the
schema is a rule

$$
Q(\bar X) \leftarrow C_1(\bar X_1), \dots, C_n(\bar X_n),
$$

where $C_1, \dots, C_n$ are relation names of the schema, each argument tuple $\bar X_i$ is a tuple of
variables whose length is the arity of $C_i$, and the head $\bar X$ is a tuple of variables, its
length being the output arity of $Q$. The query is range restricted: every variable of the head
occurs in the body. There are no constants and no explicit equalities: an equality is expressed by
repeating a variable. The body is read as a bag of atoms, so the same atom may occur several times,
and each occurrence counts.

A bag database $D$ over the schema assigns to each relation name $C$ of arity $k$ a bag relation
$C^D$: a finite bag of $k$-tuples, given by a multiplicity $|t|_{C^D} \in \mathbb{N}$ for each
$k$-tuple $t$, where $|t|_{C^D} = 0$ means that $t$ does not occur in $C^D$.

An assignment mapping of $Q$ into $D$ is a map $\theta$ from the variables of $Q$ to values occurring
in $D$ that sends every body atom to a tuple occurring in its relation, that is,
$|\theta(\bar X_i)|_{C_i^D} \ge 1$ for $i = 1, \dots, n$, where $\theta$ acts on a tuple entry by
entry. The answer $Q(D)$ is the bag of tuples in which a tuple $t$ has multiplicity

$$
|t|_{Q(D)} = \sum_{\theta \,:\, \theta(\bar X) = t} \ \prod_{i=1}^{n} |\theta(\bar X_i)|_{C_i^D},
$$

the sum running over the assignment mappings $\theta$ of $Q$ into $D$ with $\theta(\bar X) = t$; it
is $0$ when there is none. So each assignment mapping contributes the product of the multiplicities
of the tuples its body atoms are sent to, and an atom that occurs $k$ times in the body contributes
the multiplicity of its tuple as $k$ separate factors.

**Boolean queries and the empty body.** A query with empty head, of output arity $0$, is Boolean.
Its answer $Q(D)$ is a bag over the single empty tuple $()$, and the natural number
$|()|_{Q(D)}$, the sum of the products over all assignment mappings of $Q$ into $D$, is the value of
$Q$ on $D$. By range restriction a query with empty body ($n = 0$) is Boolean; its only assignment
mapping is the empty map, whose product is the empty product $1$, so $|()|_{Q(D)} = 1$ on every bag
database $D$.

**Bag-set semantics** is this semantics on a database whose relations are sets, every tuple that
occurs having multiplicity $1$. Then every product is $1$, and $|t|_{Q(D)}$ is the number of
assignment mappings $\theta$ of $Q$ into $D$ with $\theta(\bar X) = t$.

## Depends on

- [CQ](conjunctive-queries-and-the-chandra-merlin-theor/cq.md), for the head tuple and the list of body atoms of a query over variables.
- [Variable assignment](conjunctive-queries-and-the-chandra-merlin-theor/assign.md)
- [Satisfaction of a conjunctive-query body](conjunctive-queries-and-the-chandra-merlin-theor/satisfies.md): an assignment mapping is an assignment that satisfies the body in the database of the tuples that occur in $D$.
- [Bag relations and bag relational algebra](../bags-and-nulls/bag-relations-and-bag-relational-algebra.md), for bag relations as finitely supported multiplicity functions.

## Sources

- Surajit Chaudhuri and Moshe Y. Vardi, "Optimization of Real Conjunctive Queries", Proceedings of the Twelfth ACM SIGACT-SIGMOD-SIGART Symposium on Principles of Database Systems (PODS 1993), pp. 59–70, <https://doi.org/10.1145/153850.153856>; §2 (bags and multiplicities, p. 60), §3.2 (logical conjunctive queries, assignment mappings, the result due to an assignment mapping and $Q(D)$, pp. 61–62) and §7 (set-valued databases, p. 67), in the copy at <https://web.cs.ucdavis.edu/~green/courses/ecs289f-w10/p59-chaudhuri.pdf>.
- Mahmoud Abo Khamis, Phokion G. Kolaitis, Hung Q. Ngo and Dan Suciu, "Bag Query Containment and Information Theory", PODS 2020, <https://doi.org/10.1145/3375395.3387645>; §2.1, paragraphs "Bag-Set Semantics" and "Bag-bag Semantics", pp. 3–4, of arXiv:1906.09727v3 (the copy read), <https://arxiv.org/abs/1906.09727v3>, for the bag-set case, where the multiplicity of an answer is a number of homomorphisms into a database without duplicates.
- Todd J. Green, "Containment of Conjunctive Queries on Annotated Relations", Proceedings of the 12th International Conference on Database Theory (ICDT 2009), pp. 296–309, <https://doi.org/10.1145/1514894.1514930>; §2, for the conventions above: argument tuples whose arities are those of their relation names, every head variable occurring in the body, the body as a bag of atoms, Boolean queries as those with empty head, and the evaluation formula (1) with $K = \mathbb{N}$, in the author's copy at <https://web.cs.ucdavis.edu/~green/papers/icdt2009_containment.pdf>.
