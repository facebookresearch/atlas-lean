# Precedence-Constrained Makespan Scheduling on Identical Machines

Does there exist a polynomial-time algorithm for scheduling precedence-constrained jobs on identical machines to minimize makespan with approximation ratio $2-\varepsilon$ for a fixed $\varepsilon>0$, or is such approximation NP-hard without assuming a unique-games-type conjecture?

An instance of $P\,\vert\,\mathrm{prec}\,\vert\,C_{\max}$ consists of a number $m\ge1$ of identical machines (part of the input), a finite set $J$ of jobs with processing times $p_j\in\mathbb{Z}_{\ge1}$, and a strict partial order $\prec$ on $J$. A schedule gives each job a start time $S_j\in\mathbb{Z}_{\ge0}$ such that

$$
S_j+p_j\le S_k\ \text{whenever } j\prec k,\qquad |\{j\in J:\ S_j\le t<S_j+p_j\}|\le m\ \text{for every } t\ge0,
$$

and its makespan is $\max_j(S_j+p_j)$. Jobs run without preemption. Let $\mathrm{OPT}$ be the least makespan. The question: are there a fixed $\varepsilon>0$ and a polynomial-time algorithm whose schedule has makespan at most $(2-\varepsilon)\,\mathrm{OPT}$ on every instance? Conversely, can NP-hardness of $(2-\varepsilon)$-approximation for every $\varepsilon>0$ be proved under the assumption P $\neq$ NP alone? The question is already open for unit processing times $p_j=1$.

## What would settle it

A polynomial-time $(2-\varepsilon)$-approximation for some fixed $\varepsilon$ would answer the algorithmic side. An unconditional NP-hardness proof for $(2-\varepsilon)$-approximation for every $\varepsilon>0$ would answer the hardness side; any NP-hardness threshold above $4/3$ would be progress.

## Status

As of 2026-12-12, Schuurman and Woeginger list the approximability of $P\,\vert\,\mathrm{prec}\,\vert\,C_{\max}$ as an open problem, and Svensson leaves unconditional hardness open, in the versions cited; this page does not certify its present status. Graham's list scheduling has ratio $2-1/m$ ([Graham's bound](../../../parallel-algorithms/precedence-constrained-list-scheduling/graham-precedence-bound.md)). Lenstra and Rinnooy Kan prove that deciding whether unit-time jobs fit in makespan $3$ is NP-complete, so no polynomial-time algorithm has ratio below $4/3$ unless P equals NP. Svensson proves that $(2-\varepsilon)$-approximation is NP-hard for every $\varepsilon>0$ assuming a variant of the unique games conjecture due to Bansal and Khot. For a fixed number of machines and unit jobs, Levey and Rothvoß obtain $(1+\varepsilon)$-approximations in time super-polynomial but well below exponential.

## Depends on

- [Precedence relation in precedence constrained scheduling](../../../../TheoryOfComputation/np-completeness/scheduling/precedence-constrained-multiprocessor-scheduling/prec.md)

## Proof depends on

None.

## Sources

- O. Svensson, "Hardness of precedence constrained scheduling on identical machines", SIAM Journal on Computing (2011), [https://theory.epfl.ch/osven/Ola%20Svensson_publications/SICOMP11b.pdf](https://theory.epfl.ch/osven/Ola%20Svensson_publications/SICOMP11b.pdf).
- P. Schuurman and G. J. Woeginger, "Polynomial time approximation algorithms for machine scheduling: ten open problems", Journal of Scheduling 2(5) (1999) 203–213.
- R. L. Graham, "Bounds on multiprocessing timing anomalies", SIAM Journal on Applied Mathematics 17(2) (1969) 416–429.
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence constraints", Operations Research 26(1) (1978) 22–35.
- E. Levey and T. Rothvoß, "A $(1+\varepsilon)$-approximation for makespan scheduling with precedence constraints using LP hierarchies", Proceedings of the 48th ACM Symposium on Theory of Computing (STOC 2016).
