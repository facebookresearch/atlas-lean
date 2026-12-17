# List scheduling with rounded processing times

Let a finite list of jobs have real
processing times $p_j \ge 0$, let $\delta > 0$, and let $m \ge 1$ identical machines run without
precedence constraints. Run list scheduling on the tick counts
$\tilde p_j = \lceil p_j / \delta \rceil$, taking the jobs in any order, and let
$\tilde C_{\mathrm{list}}$ be the makespan of the resulting schedule in ticks. For every
assignment $S = (S_1, \dots, S_m)$ of the jobs to the machines, each job occurrence exactly once,
let $C(S) = \max_i \sum_{j \in S_i} p_j$. Then

$$\delta \, \tilde C_{\mathrm{list}} \le \Bigl(2 - \frac{1}{m}\Bigr)
  \Bigl(C(S) + \delta \max_i \lvert S_i \rvert\Bigr).$$

## Sources

- derived here, for the Theorem of §II (p. 1570) of R. L. Graham, *Bounds for Certain Multiprocessing Anomalies*, Bell System Technical Journal 45(9) (1966), 1563–1581, as posted by the author (the version read), which is stated there for processing times that are not rounded, comparing two list schedules.
