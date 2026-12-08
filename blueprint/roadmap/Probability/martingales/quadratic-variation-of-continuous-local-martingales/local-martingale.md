# Local martingales in the stopped-process convention

Let $(\mathcal F_t)_{t\ge0}$ be a right-continuous filtration on a probability space. A **localizing sequence** is a nondecreasing sequence of stopping times $(T_n)_{n\ge1}$ with $T_n\to\infty$ almost surely. A real adapted process $M$ with right-continuous paths is a **local martingale** if some localizing sequence makes every full stopped process $M^{T_n}_t=M_{t\wedge T_n}$ an $(\mathcal F_t)$-martingale. A **continuous local martingale** also has continuous paths. More generally, a property of processes holds locally if it holds for the stopped processes along some localizing sequence.

Each stopped process starts at $M_0$, which is therefore integrable. No initial-value subtraction, mask on $\{T_n=0\}$, or uniform-integrability requirement is part of this definition. A true martingale here means that $M_t$ is integrable for each deterministic $t$ and $\mathbb E[M_t\mid\mathcal F_s]=M_s$ almost surely for $s\le t$, together with adaptedness.

## Depends on

- [Filtrations and stopping times](../stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) for right-continuous filtrations, adaptedness and stopped processes.

## Conventions

Spreij works under the usual conditions (right continuity and completeness) in §4 and uses $M^{T_n}\mathbf 1_{\{T_n>0\}}$ with uniformly integrable stopped martingales. Exercise 4.8 discusses the version using $M^{T_n}-M_0$. Proposition 4.3 explicitly equates the unmasked, masked and uniformly integrable formulations at a zero start under those conditions. This is not a blanket equivalence for an arbitrary nonintegrable $M_0$. Dey's definition of continuous local martingale is also for a zero start and uses uniform integrability.

## Sources

- P. J. C. Spreij, [*Stochastic integration*](https://staff.fnwi.uva.nl/p.j.c.spreij/onderwijs/master/si2.pdf), May 11, 2007, §4, Definitions 4.1–4.2 and Proposition 4.3 (p. 23), Exercise 4.8 (p. 25).
- P. S. Dey, [MATH 562, Lecture 11: Local Martingale](https://psdey.web.illinois.edu/MATH562FA23/lec11.pdf), University of Illinois, Fall 2023, §11.1, Definition 11.1 (p. 11–1), for the continuous zero-start convention.
