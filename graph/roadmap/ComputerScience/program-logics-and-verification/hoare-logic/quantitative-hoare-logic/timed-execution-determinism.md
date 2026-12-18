# Determinism of timed IMP execution

Let $c$ be a command of integer-state IMP, $s,t,u$ states mapping strings to integers and $p,q\in\mathbb N$ execution times. Write $(c,s)\Rightarrow_p t$ for a terminating run from $s$ to $t$ taking $p$ time units. Two runs of the same command from the same state agree on both the final state and the time:

$$
(c,s)\Rightarrow_p t \quad\land\quad (c,s)\Rightarrow_q u
\quad\Longrightarrow\quad t=u \quad\land\quad p=q.
$$

## Depends on

- [Timed big-step semantics of IMP with integer states](big-step-semantics-of-imp-with-execution-time.md)

## Proof depends on

None.

## Sources

- M. P. L. Haslbeck and T. Nipkow, "Hoare logics for time bounds: a study in meta theory", *Tools and Algorithms for the Construction and Analysis of Systems (TACAS 2018)*, LNCS 10805, Springer, 2018, pp. 155–171, <https://doi.org/10.1007/978-3-319-89960-2_9>, Section 2, p. 156 (deterministic IMP, final state and execution time).
- M. P. L. Haslbeck, *Verified Quantitative Analysis of Imperative Algorithms*, doctoral dissertation, Technische Universität München, 2021, <https://mediatum.ub.tum.de/doc/1596032/1596032.pdf>, Section 2.1, p. 8, and Section 2.3, p. 17 (determinism in the proof of Lemma 9).
- M. P. L. Haslbeck and T. Nipkow, "Hoare Logics for Time Bounds", *Archive of Formal Proofs*, 2018, [release of February 6, 2026](https://isa-afp.org/release/afp-Hoare_Time-2026-02-06.tar.gz), `Big_StepT`, Sections 3.1 and 3.4 (`big_step_t`, `big_step_t_determ2`, `bigstep_det`).
