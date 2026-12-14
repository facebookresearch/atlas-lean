# Coffman–Graham optimal two-processor scheduling

Coffman and Graham showed that for unit-time jobs with arbitrary precedence constraints on two identical processors, labelling jobs lexicographically from the end and then list scheduling by decreasing label produces a schedule of minimum length.

**Theorem (Coffman and Graham, 1972).** Let $J = \{1, \dots, n\}$ be a set of jobs with unit processing times and let $\prec$ be a strict partial order on $J$ (precedence constraints). A *two-processor schedule* assigns integer start times $t_j \ge 0$ with at most two jobs per start time and $t_j + 1 \le t_{j'}$ whenever $j \prec j'$; its length is $\max_j t_j + 1$ (and $0$ if $n = 0$). Let $H$ be the transitive reduction of $\prec$ (its covering relation) and, for a job $j$, let $\operatorname{succ}(j)$ be its immediate successors in $H$. Compare finite sequences of integers lexicographically, a proper prefix being smaller than its extensions. The *Coffman–Graham labelling* $\alpha \colon J \to \{1, \dots, n\}$ is built for $t = 1, \dots, n$: among unlabelled jobs all of whose immediate successors are labelled, choose one whose sequence of successor labels, written in decreasing order, is lexicographically smallest (ties broken arbitrarily), and give it label $t$. The *list schedule* by $\alpha$ fills time slots $0, 1, 2, \dots$ in order: at each slot it starts the (at most) two unscheduled jobs with largest labels among those all of whose predecessors started at earlier slots. Then the list schedule by any Coffman–Graham labelling is a two-processor schedule of minimum length, and it is computed in time polynomial in $n$.

## Expansion

Feasibility is immediate since a job starts only after all its predecessors. For optimality, let the list schedule have length $T$. Coffman and Graham's argument does not partition all jobs into totally ordered blocks; that is impossible in general (for $a \prec b \prec c$ and a job $x$ incomparable to all three, no such partition containing $x$ certifies the optimum $3$). Instead, walking backwards from the last slot, it identifies critical slots: slots with an idle processor, and slots in which a job is scheduled while a job of larger label is scheduled later. These slots split the schedule into segments, and from each segment it selects the set $S_i$ consisting of the jobs whose labels are at least the label of the segment's critical job, omitting the low-labelled companion jobs of the boundary slots. The monotonicity property of the labelling (a job with a larger label had a lexicographically larger sequence of successor labels when it was labelled) together with the list rule shows that every job of $S_i$ precedes every job of $S_{i+1}$ in $\prec$, and that the list schedule uses exactly $\lceil |S_i|/2 \rceil$ slots for segment $i$, so $T = \sum_i \lceil |S_i|/2 \rceil$. Any two-processor schedule must process all of $S_1$ before any job of $S_2$, and so on, using at least $\lceil |S_i|/2 \rceil$ slots for $S_i$, so its length is at least $T$. The labelling and the list schedule are computable in $O(n^{2})$ time with straightforward data structures.

Key unstated prerequisites needed before this node is ready for formalization:

- Transitive reduction (covering relation) of a finite strict partial order.
- Lexicographic comparison of decreasing integer sequences and the monotonicity property of the Coffman–Graham labelling.
- The structural lemma: the list schedule determines disjoint job sets $S_1, \dots, S_s$, with every job of $S_i$ preceding every job of $S_{i+1}$, such that its length is $\sum_i \lceil |S_i|/2 \rceil$.
- Lower bound: if every job of $S_i$ precedes every job of $S_{i+1}$, every two-processor schedule has length at least $\sum_i \lceil |S_i|/2 \rceil$.

## Depends on

- [Transitive reduction of a digraph](../../../GraphTheory/directed-graphs/directed-acyclic-graphs-and-topological-orders/trans-reduction.md)

## Proof depends on

- [Transitive reduction of a digraph](../../../GraphTheory/directed-graphs/directed-acyclic-graphs-and-topological-orders/trans-reduction.md)

## Sources

- E. G. Coffman Jr. and R. L. Graham, "Optimal scheduling for two-processor systems", Acta Informatica 1(3) (1972), 200–213, [https://doi.org/10.1007/bf00288685](https://doi.org/10.1007/bf00288685) (main theorem that the labelling algorithm yields minimum-length two-processor schedules for unit-time jobs with precedence constraints, with the proof via critical jobs and the resulting chain of job sets).
