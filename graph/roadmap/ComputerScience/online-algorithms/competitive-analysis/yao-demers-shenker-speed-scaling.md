# Yao–Demers–Shenker: energy-optimal speed scaling

Yao, Demers and Shenker modelled a processor whose power grows as the speed to the power $\alpha$, gave a polynomial-time critical-interval algorithm computing an energy-optimal feasible schedule for jobs with release times and deadlines, and showed the online Average Rate heuristic is $2^{\alpha - 1}\alpha^{\alpha}$-competitive.

**Theorem (Yao–Demers–Shenker, 1995).** Consider a finite nonempty set of jobs $j$ with release times $r_j$, deadlines $d_j > r_j$ and work $w_j > 0$, to be processed preemptively on a single processor whose speed $s(t) \ge 0$ may vary with time, with power $P(s) = s^{\alpha}$ for a constant $\alpha > 1$ and energy $\int P(s(t))\,dt$; a schedule is feasible if each job receives $w_j$ units of work within $[r_j, d_j]$. (a) The critical-interval algorithm, which repeatedly finds an interval $I = [z, z']$ maximizing the density $g(I) = \sum_{j : [r_j, d_j] \subseteq I} w_j / (z' - z)$, schedules those jobs at constant speed $g(I)$ by earliest deadline first, removes them, and contracts $I$ out of the time line, computes a feasible schedule of minimum energy in time polynomial in the number of jobs. (b) The online Average Rate algorithm, which at time $t$ runs at speed $\sum_{j : t \in [r_j, d_j]} w_j/(d_j - r_j)$ and processes by earliest deadline first, is feasible and uses at most $2^{\alpha - 1} \alpha^{\alpha}$ times the minimum energy, for every instance.

## Expansion

For (a), convexity of $P$ implies that an optimal schedule runs at constant speed on each interval of a decomposition into critical intervals, and that the densest interval $I$ must run at exactly its density: running slower on $I$ would leave some job of $I$ unfinished, and any schedule doing the work of the jobs inside $I$ in time $|I|$ uses at least $|I| \cdot g(I)^\alpha$ energy by Jensen's inequality. Earliest deadline first at speed $g(I)$ is feasible for these jobs, and induction on the instance obtained by contracting $I$ completes the proof. For (b), the average-rate speed admits a feasible allocation by giving each job its density throughout its window. Earliest deadline first is therefore feasible at this same speed, though its allocation may differ, and the energy bound comes from comparing $\int (\sum_j \mathbf{1}[t \in [r_j, d_j]]\, w_j/(d_j - r_j))^\alpha\,dt$ with the energy of the optimal schedule of (a) through convexity estimates on each critical interval.

Key unstated prerequisites needed before this node is ready for formalization:

- Preemptive scheduling with release times and deadlines, and feasibility of earliest deadline first at a given speed.
- Convexity of $s \mapsto s^\alpha$ and Jensen's inequality for the energy of a fixed amount of work in a fixed time.
- The critical-interval decomposition of an energy-optimal schedule.
- The comparison of the Average Rate energy with the optimal energy, giving the factor $2^{\alpha-1}\alpha^\alpha$.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Yao, A. Demers and S. Shenker, “A scheduling model for reduced CPU energy”, *Proceedings of the 36th Annual IEEE Symposium on Foundations of Computer Science (FOCS 1995)* (1995), 374–382, [doi:10.1109/sfcs.1995.492493](https://doi.org/10.1109/sfcs.1995.492493) (the optimal offline critical-interval algorithm and the competitive bound for the Average Rate heuristic, as stated in the abstract).
