# Kalyanasundaram–Pruhs: speed is as powerful as clairvoyance

Kalyanasundaram and Pruhs showed that for preemptive single-machine scheduling to minimize total flow time without knowing job sizes, Shortest Elapsed Time First on a machine of speed $1 + \varepsilon$ is $(1 + 1/\varepsilon)$-competitive against the optimal clairvoyant unit-speed schedule.

**Theorem (Kalyanasundaram–Pruhs, 2000).** Jobs $j = 1, \dots, N$ have release times $r_j \ge 0$ and processing requirements $p_j > 0$; a job becomes known at its release time, and its requirement $p_j$ is learned only when it completes (non-clairvoyance). A single machine of speed $s$ processes, at each time, a set of available jobs with total rate at most $s$ (preemption allowed, so work can be divided among several jobs); job $j$ completes at time $C_j$ when it has received $p_j$ units of work, and the objective is the total flow time $\sum_j (C_j - r_j)$. *Shortest Elapsed Time First* (SETF) always processes the unfinished released jobs that have so far received the least processing, sharing the rate equally among such jobs when there are ties (processor sharing). For every $\varepsilon > 0$ and every finite instance,

$$
\sum_j \bigl(C_j^{\mathrm{SETF},\,1+\varepsilon} - r_j\bigr) \le \Bigl(1 + \frac{1}{\varepsilon}\Bigr) \sum_j \bigl(C_j^{\ast} - r_j\bigr),
$$

where $C^{\mathrm{SETF},1+\varepsilon}$ are the completion times of SETF on a machine of speed $1 + \varepsilon$ and $C^\ast$ those of an optimal clairvoyant preemptive schedule on a machine of speed $1$.

Without extra speed the situation is different: Motwani, Phillips and Torng showed that every deterministic non-clairvoyant algorithm has competitive ratio $\Omega(N^{1/3})$ for total flow time on one machine, so no deterministic non-clairvoyant algorithm has a ratio bounded independently of the number of jobs.

## Expansion

SETF has a level structure: for every threshold $x \ge 0$ and every time $t$, SETF never processes a job whose elapsed processing is at least $x$ while some released unfinished job has elapsed processing below $x$. Consequently, for every $x$, the work that SETF performs on the truncated instance in which each job $j$ is replaced by $\min\{p_j, x\}$ is performed in a work-conserving way, at speed $1 + \varepsilon$. The proof in the source compares SETF on the faster machine with the optimal clairvoyant schedule through these truncated instances and an amortized (time-integrated) charging of flow time, not through a pointwise comparison of the numbers of unfinished jobs at each time: a work comparison alone does not compare job counts, because many small unfinished jobs can carry less remaining work than one large job. The processor-sharing tie rule is an idealization; an implementable preemptive schedule approximates it by time slicing with arbitrarily small loss.

Key unstated prerequisites needed before this node is ready for formalization:

- Online preemptive single-machine scheduling, non-clairvoyance, processor sharing and total flow time.
- Speed augmentation: comparison of an online algorithm on a machine of speed $1 + \varepsilon$ with an optimal schedule on a machine of speed $1$.
- The level structure of SETF and work conservation on truncated instances $\min\{p_j, x\}$.
- The source's integrated charging lemma bounding the total flow time of SETF at speed $1 + \varepsilon$ by $(1 + 1/\varepsilon)$ times the total flow time of any unit-speed schedule, which replaces a pointwise comparison of unfinished-job counts.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Kalyanasundaram and K. Pruhs, “Speed is as powerful as clairvoyance”, *Journal of the ACM* 47(4) (2000), 617–643, [doi:10.1145/347476.347479](https://doi.org/10.1145/347476.347479) (the SETF result for total flow time with speed $1 + \varepsilon$, as stated in the abstract).
- R. Motwani, S. Phillips and E. Torng, “Nonclairvoyant scheduling”, *Theoretical Computer Science* 130(1) (1994), 17–47, [doi:10.1016/0304-3975(94)90151-1](https://doi.org/10.1016/0304-3975(94)90151-1) (the $\Omega(N^{1/3})$ lower bound for deterministic non-clairvoyant algorithms for total flow time, as stated in the abstract).
