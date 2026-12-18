# Improved semi-naive evaluation of Datalog

For a Datalog program $P$ over a signature with one arity per relation name and a finite
instance $I$ over the extensional schema of $P$, form the directed graph on the
intensional predicates of $P$. Draw $T\to R$ if a rule for $R$ has a body atom with predicate
$T$. Group predicates by mutual reachability, allowing paths of length zero. Process the
resulting strongly connected components in any topological order: each edge between
distinct components goes from an earlier component to a later one.

For a component $C$, use the rules whose heads belong to $C$. The fixed input for this step
consists of $I$ and the facts already computed for earlier components. Start with $J_0=\varnothing$.
Let $\Delta_1$ contain exactly the heads of ground rule instances with all body facts in the
fixed input, including rules with empty body.

For $i\ge 1$, set $J_i=J_{i-1}\cup\Delta_i$. To compute $\Delta_{i+1}$, consider ground
instances with every body atom outside $C$ in the fixed input. List the body facts in $C$
in occurrence order as $B_1,\ldots,B_m$. For each $j$ with $1\le j\le m$, take the head if

$$
B_k\in J_i\ (k<j),\qquad B_j\in\Delta_i,\qquad B_k\in J_{i-1}\ (k>j).
$$

Collect these heads over all rules, instances and choices of $j$, and remove $J_i$.
This difference is $\Delta_{i+1}$. When it is empty, keep $J_i$ as the facts of $C$.
The result comprises the input and the facts retained for all components.

## Depends on

- [Datalog programs and the immediate consequence operator](datalog-programs-and-the-immediate-consequence-operator.md)
- [Schema](../conjunctive-queries-and-join-processing/conjunctive-queries/schema.md)
- [Ground](ground-3.md)
- [Strong connectivity as an equivalence relation](../../graph-algorithms/traversal-and-connectivity/strongly-connected-components/strongly-connected-setoid.md)
- [Topological order](../../graph-algorithms/traversal-and-connectivity/topological-sorting/is-topological-order.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995, §§3.1–3.3 (pp. 31–34), §12.1 (Definitions 12.1.1 and 12.1.2 and the extensional schema, pp. 276–277) and §13.1, the rule variants and Algorithms 13.1.1 and 13.1.2 (pp. 314–316).
