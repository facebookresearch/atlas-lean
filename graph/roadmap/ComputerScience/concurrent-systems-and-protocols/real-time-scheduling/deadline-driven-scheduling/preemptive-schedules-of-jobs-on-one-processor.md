# Preemptive schedules of jobs on one processor

A *job* $J = (r, e, d)$ has a release time $r \ge 0$, an execution requirement $e \ge 0$ and an absolute deadline $d \ge r$, all real numbers, with the interpretation that it needs $e$ units of processor time within the interval $[r, d)$; $e = 0$ and $d = r$ are allowed.

A *preemptive schedule* of finitely many independent jobs $J_1, \dots, J_n$, $J_j = (r_j, e_j, d_j)$, on one processor is a Lebesgue-measurable map $\sigma : \mathbb{R} \to \{0, 1, \dots, n\}$, where $\sigma(t) = j \ge 1$ means that $J_j$ executes at time $t$ and $\sigma(t) = 0$ that the processor is idle, such that no job executes before its release: $\sigma(t) = j \ge 1$ implies $t \ge r_j$. In particular the processor is idle at every negative time. A job may be interrupted and resumed later at no cost, and a schedule need not meet the deadlines or stop running a job once it has received its execution requirement.

## Sources

- J. Goossens, S. Funk and S. Baruah, *Priority-driven scheduling of periodic task systems on multiprocessors*, technical report TR01-024, Department of Computer Science, University of North Carolina at Chapel Hill, <http://www.cs.unc.edu/techreports/01-024.pdf>; published in *Real-Time Systems* 25(2–3):187–205, 2003; the section, theorem and footnote numbers below are those of the technical report, Section 2.1: jobs $J_j = (r_j, e_j, d_j)$ that need $e_j$ units of execution over $[r_j, d_j)$.
- M. Sojka, *Deadline-driven scheduling*, lecture slides for Real-Time Systems, Czech Technical University in Prague, 22 November 2023, <https://rtime.felk.cvut.cz/psr/prednasky/3/03-rts.pdf>, slide 7: independent jobs with arbitrary release times and deadlines, preemption allowed.
