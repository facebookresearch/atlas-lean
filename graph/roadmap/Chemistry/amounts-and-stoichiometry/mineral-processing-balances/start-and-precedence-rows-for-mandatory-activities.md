# Start and precedence rows for mandatory activities

Consider the basic discrete-time formulation of a resource-constrained
project. Its ordinary activities are $A=\{1,\ldots,n\}$, with integer
durations $p_i\ge 0$ and an acyclic precedence relation given by arcs $E$.
Let $H=\{0,\ldots,T\}$ be the integer horizon. For each ordinary activity
$i$, let $ES_i$ and $LS_i$ be its earliest and latest allowed integer
start times, with $0\le ES_i\le LS_i\le T$.

Use the single-start, start-time and finish-to-start rows of the
binary start formulation linked below, whose durations are positive. Here
a duration may also be zero, and $T$ need only bound the latest starts.
Specify an individual start window

$$
W_i=\{t\in H:ES_i\le t\le LS_i\}\qquad(i\in A).
$$

In the single-start row for $i$, sum its binary start indicators only
over $W_i$. In the precedence row for $(i,j)\in E$, use $W_i$ for the
predecessor's start and $W_j$ for the successor's start. When writing an
activity's start time over all of $H$, take its indicators outside its
window to be zero. Only these rows for ordinary activities are used here,
not the objective, resource bounds or dummy activities.

## Depends on

- [Binary start variables for project schedules](../../../Geometry/convex-geometry/linear-and-integer-optimization/integer-programming/time-indexed-project-schedules/binary-start-formulation.md)
- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Binary relation as a set of ordered pairs](../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)
- [Acyclic digraph](../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/is-acyclic.md)
- [Mixed-integer linear programs](../../../Geometry/convex-geometry/linear-and-integer-optimization/integer-programming/mixed-integer-linear-models/mixed-integer-linear-program.md)

## Proof depends on

None.

## Sources

- O. Koné, C. Artigues, P. Lopez and M. Mongeau, [*Event-based MILP models for resource-constrained project scheduling problems*](https://www.math.univ-toulouse.fr/~mongeau/COR-authors.pdf), author version, §1.1, pp. 3–4, (1); §1.3, p. 4; §2.1, p. 5, (4), (6) and the start-time expression following (9).
- O. Koné, C. Artigues, P. Lopez and M. Mongeau, *Event-based MILP models for resource-constrained project scheduling problems*, *Computers & Operations Research* 38(1) (2011), 3–13, DOI 10.1016/j.cor.2009.12.011 (not read; unverified).
