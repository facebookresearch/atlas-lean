# Cluster task placement by feasibility and scoring

To place a task, separate hard constraints from preferences. A resource-rich machine is not feasible if it violates a required placement constraint; a high score cannot make it feasible.

For a pending task, the Borg scheduling model first filters machines by hard constraints and sufficient available resources, counting resources of lower-priority tasks eligible for eviction. In a resource-vector formulation of this step, with demand $d$ and effective capacity $c(m)$, a candidate machine $m$ must satisfy each hard predicate and $d_j\le c_j(m)$ for every modeled resource $j$. The second step selects from feasible candidates using scores reflecting preferences and built-in criteria such as disruption, package locality, failure-domain spread and packing quality. It does not assert an optimum over all possible placements of all pending jobs.

For example, a task needing two CPUs and four units of memory cannot use a machine offering three CPUs but only two units of effective memory. If the feasible set is empty no score produces a placement. The scheduler may search a sample of feasible machines rather than exhaustively evaluate the entire cluster.

## Depends on

None.

## Proof depends on

None.

## Sources

- Abhishek Verma, Luis Pedrosa, Madhukar Korupolu, David Oppenheimer, Eric Tune and John Wilkes, [Large-scale cluster management at Google with Borg](https://doi.org/10.1145/2741948.2741964), EuroSys 2015, §3.2 (“Scheduling”) and §3.4 (“Relaxed randomization”).
