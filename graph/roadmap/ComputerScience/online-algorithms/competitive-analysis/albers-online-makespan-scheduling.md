# Albers: better bounds for online makespan scheduling

Albers gave a deterministic online algorithm for makespan scheduling on $m$ identical machines whose makespan is at most $1.923$ times optimal for every $m$, and proved that for $m \ge 80$ no deterministic online algorithm has competitive ratio below $1.852$.

**Theorem (Albers, 1999).** Fix an integer $m \ge 1$. In *online makespan scheduling on $m$ identical machines*, a finite nonempty sequence of jobs with processing times $p_1, \dots, p_N > 0$ is revealed one job at a time, and each job must be assigned irrevocably to one of the $m$ machines on arrival, before the next job is revealed; the cost of the resulting schedule is its makespan, the maximum over machines of the total processing time assigned to it. Let $\mathrm{OPT}(\sigma) > 0$ denote the minimum makespan of any assignment of the job sequence $\sigma$. A deterministic online algorithm $A$ is *$c$-competitive* if $A(\sigma) \le c \cdot \mathrm{OPT}(\sigma)$ for every such $\sigma$, and its *competitive ratio* is $\sup_\sigma A(\sigma)/\mathrm{OPT}(\sigma)$.

(a) There is a deterministic online algorithm that, for every $m \ge 1$, is $1.923$-competitive.

(b) For every $m \ge 80$, every deterministic online algorithm for $m$ machines has competitive ratio at least $1.852$.

Comparison with list scheduling, whose competitive ratio is $2 - 1/m$ (Graham): the bound $1.923$ is smaller than $2 - 1/m$ exactly when $m \ge 13$, since $2 - 1/12 \lt 1.92 \lt 1.923 \lt 2 - 1/13$. Because $m$ is known to the algorithm, running list scheduling when $m \le 12$ and Albers' algorithm when $m \ge 13$ gives, for every $m$, a deterministic online algorithm with competitive ratio at most $\min\{1.923,\ 2 - 1/m\}$; Albers' algorithm itself is not claimed to attain $2 - 1/m$ for small $m$.

## Expansion

The algorithm keeps the machines sorted by current load and maintains a fixed fraction of them (a fraction depending only on the constant $1.923$, not on the input) at comparatively low load, so that a large job arriving later can be placed on one of them without exceeding the target. An arriving job is placed on the least loaded machine among the more heavily loaded group whenever the resulting load stays within $1.923$ times lower bounds on the optimum computed from the jobs seen so far (such as the average load and the largest processing time); otherwise it is placed on the least loaded machine overall. The analysis is a case distinction on the configuration at the moment the makespan is attained, comparing it with these lower bounds on $\mathrm{OPT}$. The lower bound in (b) is an adaptive adversary: for a deterministic algorithm the adversary can simulate the algorithm and choose each next processing time depending on the current assignment, which is equivalent to fixing the resulting sequence in advance; it forces every algorithm into a configuration whose makespan is at least $1.852 \cdot \mathrm{OPT}$ (more precisely, ratios arbitrarily close to or above $1.852$).

The comparison clause uses only the closed form $2 - 1/m$ of the list-scheduling ratio and the numerical values $2 - 1/12 \approx 1.9167$ and $2 - 1/13 \approx 1.9231$.

Key unstated prerequisites needed before this node is ready for formalization:

- Online makespan scheduling, the competitive ratio with no additive constant (scaling processing times by a positive factor scales the makespan of each fixed assignment and hence $\mathrm{OPT}$, but may change an algorithm’s assignment), and the lower bounds $\mathrm{OPT} \ge \max\{\max_j p_j,\ \frac{1}{m}\sum_j p_j\}$.
- Graham's bound: list scheduling has makespan at most $(2 - 1/m)\,\mathrm{OPT}$.
- For deterministic algorithms, an adversary that chooses each job depending on the algorithm's previous assignments yields a fixed job sequence with the same execution.
- Albers' case analysis for the $1.923$ upper bound and her adversary construction for $m \ge 80$.

## Depends on

- [Makespan](../../approximation-algorithms/approximation-for-scheduling/list-scheduling-on-identical-machines/makespan.md)
- [Online request-serving problem and competitive ratio](online-problem-and-competitive-ratio.md)
- [Graham's bound for list scheduling](../../approximation-algorithms/approximation-for-scheduling/list-scheduling-on-identical-machines/list-schedule-approx.md)

## Proof depends on

- [Makespan](../../approximation-algorithms/approximation-for-scheduling/list-scheduling-on-identical-machines/makespan.md)
- [Online request-serving problem and competitive ratio](online-problem-and-competitive-ratio.md)
- [Graham's bound for list scheduling](../../approximation-algorithms/approximation-for-scheduling/list-scheduling-on-identical-machines/list-schedule-approx.md)
- [Adaptive and oblivious adversaries coincide for deterministic strategies](adaptive-equals-oblivious-for-deterministic-strategies.md)

## Sources

- S. Albers, “Better Bounds for Online Scheduling”, *SIAM Journal on Computing* 29(2) (1999), 459–473, [doi:10.1137/s0097539797324874](https://doi.org/10.1137/s0097539797324874) (main results as stated in the abstract and introduction: the $1.923$-competitive deterministic algorithm for all $m$ and the lower bound $1.852$ for $m \ge 80$).
