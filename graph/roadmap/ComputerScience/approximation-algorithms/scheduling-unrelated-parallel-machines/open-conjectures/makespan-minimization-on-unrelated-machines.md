# Makespan Minimization on Unrelated Machines

Does there exist a constant $\alpha<2$, independent of the number of machines, and a polynomial-time $\alpha$-approximation algorithm for makespan minimization on unrelated parallel machines? The best known ratio is $2-1/m$ on $m$ machines, which tends to $2$, and approximation below $3/2$ is NP-hard.

An instance of $R\,\Vert\,C_{\max}$ consists of a finite set $M$ of $m\ge1$ machines, a finite set $J$ of $n\ge1$ jobs, and processing times $p_{ij}\in\mathbb{Z}_{\ge0}$ for every $i\in M$ and $j\in J$. An assignment is a map $\sigma:J\to M$, and its makespan is

$$
C_{\max}(\sigma)=\max_{i\in M}\sum_{j:\ \sigma(j)=i}p_{ij}.
$$

Let $\mathrm{OPT}$ be the least makespan. An $\alpha$-approximation algorithm outputs, in time polynomial in $n$, $m$ and $\sum_{i,j}\log(p_{ij}+2)$, an assignment of makespan at most $\alpha\,\mathrm{OPT}$. The question: is there a constant $\alpha<2$, the same for all instances and all $m$, and a polynomial-time $\alpha$-approximation algorithm? The number of machines $m$ is part of the input, so the ratio $2-1/m$ of Shchepin and Vakhania does not answer it. A negative answer means that no such algorithm exists for any $\alpha<2$. A separate and stronger negative resolution would be NP-hardness of $(2-\varepsilon)$-approximation for every fixed $\varepsilon>0$; that implies the nonexistence only under the assumption P $\neq$ NP, and the nonexistence does not imply NP-hardness.

## What would settle it

A polynomial-time $(2-\varepsilon)$-approximation algorithm for some fixed $\varepsilon>0$ would answer the question positively. A reduction proving NP-hardness of $(2-\varepsilon)$-approximation for every $\varepsilon>0$, or any hardness threshold above $3/2$, would be progress on the negative side.

## Status

As of 2026-12-12, Lenstra, Shmoys and Tardos, and the open-problem list of Schuurman and Woeginger, pose closing the gap between $3/2$ and $2$ as open in the versions cited; this page does not certify its present status. Lenstra, Shmoys and Tardos give a $2$-approximation by rounding a linear program ([their rounding theorem](../exists-assignment-load-le.md)) and prove that deciding whether $\mathrm{OPT}\le2$ is NP-hard, so no polynomial-time algorithm has ratio below $3/2$ unless P equals NP; the decision problem with makespan $2$ is [NP-complete](../../../../TheoryOfComputation/np-completeness/scheduling/parallel-machine-scheduling/unrelated-machines-makespan-two-np-compl.md). Shchepin and Vakhania improve the ratio to $2-1/m$. In the restricted assignment special case, $p_{ij}\in\{p_j,\infty\}$, Svensson shows that the configuration LP estimates the optimum within $33/17+\varepsilon$, while the configuration LP for the general problem has integrality gap $2$ (Verschae and Wiese).

## Depends on

- [UNRELATED PARALLEL MACHINES WITH MAKESPAN 2 as a decision problem](../../../../TheoryOfComputation/np-completeness/scheduling/parallel-machine-scheduling/unrelated-machines-makespan-two-dec.md)

## Proof depends on

None.

## Sources

- J. K. Lenstra, D. B. Shmoys and É. Tardos, "Approximation algorithms for scheduling unrelated parallel machines", Mathematical Programming 46 (1990) 259–271, [https://research.tue.nl/nl/publications/approximation-algorithms-for-scheduling-unrelated-parallel-machin-3](https://research.tue.nl/nl/publications/approximation-algorithms-for-scheduling-unrelated-parallel-machin-3).
- P. Schuurman and G. J. Woeginger, "Polynomial time approximation algorithms for machine scheduling: ten open problems", Journal of Scheduling 2(5) (1999) 203–213.
- O. Svensson, "Santa Claus schedules jobs on unrelated machines", SIAM Journal on Computing (2012).
- J. Verschae and A. Wiese, "On the configuration-LP for scheduling on unrelated machines", Journal of Scheduling (2014).
