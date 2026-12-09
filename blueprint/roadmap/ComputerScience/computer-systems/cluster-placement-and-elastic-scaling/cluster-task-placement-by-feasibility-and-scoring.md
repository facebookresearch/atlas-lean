# Cluster task placement by feasibility and scoring

To place a task, separate hard constraints from preferences: a machine that violates a required constraint or lacks resources is not a candidate, however well it would score, and among the feasible machines examined the highest-scoring one is chosen.

For a pending task, the Borg scheduling model has two steps. *Feasibility checking* finds machines that meet the task's constraints and have enough "available" resources, which include resources assigned to lower-priority tasks that can be evicted. In a resource-vector formulation of this step, with demand vector $d$ and available capacity $c(m)$ (free resources plus those of evictable lower-priority tasks), a machine $m$ is feasible when it satisfies every hard constraint and $d_j \le c_j(m)$ for every modeled resource $j$. *Scoring* then assigns each feasible machine examined a measure of goodness that takes user preferences into account but is mostly driven by built-in criteria: minimizing the number and priority of preempted tasks, preferring machines that already hold the task's packages, spreading tasks across power and failure domains, and packing quality. The task is assigned to a feasible machine of highest score among the machines examined; the source does not specify how ties are broken.

The machines examined are either all machines or, under relaxed randomization, the machines visited in a random order until "enough" feasible machines have been found; the scheduler then selects the best within that set, so the chosen machine need not be the best feasible machine of the whole cell. If the selected machine does not have enough free resources for the task, lower-priority tasks are preempted, from lowest to highest priority, until it does. The rule does not assert an optimum over all possible placements of all pending tasks.

For example, a task needing two CPUs and four units of memory cannot use a machine offering three CPUs but only two units of available memory. If no examined machine is feasible, no score produces a placement.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Verma, L. Pedrosa, M. Korupolu, D. Oppenheimer, E. Tune and J. Wilkes, "Large-scale cluster management at Google with Borg", *Proceedings of the Tenth European Conference on Computer Systems (EuroSys '15)*, Bordeaux, 2015, doi:[10.1145/2741948.2741964](https://doi.org/10.1145/2741948.2741964); open copy from the authors' institution: <https://research.google.com/pubs/archive/43438.pdf>. §3.2 ("Scheduling"): feasibility checking and scoring, which picks one of the feasible machines; available resources including those of evictable lower-priority tasks; the scoring criteria; preemption from lowest to highest priority when the selected machine lacks resources. §3.4 ("Scalability"), paragraph "Relaxed randomization": machines examined in random order until enough feasible machines are found, and the best within that set selected.
