# Graham's bound for multiprocessing timing anomalies

Changing the priority list, shortening task times, relaxing precedence constraints or changing the number of machines can lengthen a greedy list schedule, but never by more than the factor $1 + (n-1)/n'$.

**List scheduling.** There are $n$ identical processors, a finite set $T$ of tasks, a partial order $\prec$ on $T$ (if $T_i \prec T_j$, $T_j$ cannot start before $T_i$ finishes) and processing times $\mu : T \to [0, \infty)$; once started, a task runs without interruption. A *task list* $L$ is a linear ordering of $T$. Whenever a processor becomes free, at time $0$ or when some task completes, it scans $L$ from the beginning and starts the first task that has not begun and whose predecessors have all finished; if there is none it idles until some processor completes a task; ties between processors go to the lower-indexed one. The *finishing time* $\omega$ is the least time by which all tasks are complete.

**Theorem (Graham).** Run the tasks once with order $\prec$, times $\mu$, list $L$ and $n$ processors, with finishing time $\omega > 0$, and once with order $\prec'$, times $\mu'$, list $L'$ and $n'$ processors, with finishing time $\omega'$, where $\mu'(T) \le \mu(T)$ for every task and $\prec' \subseteq \prec$ (every constraint of the second run is one of the first). Then

$$\frac{\omega'}{\omega} \le 1 + \frac{n - 1}{n'} .$$

The bound is best possible as a function of $n$ and $n'$: for each of the four changes alone (list, times, order, number of processors) there are instances whose ratio is arbitrarily close to it.

*Special cases.* With $n' = n$ the bound is $2 - 1/n$: any two list schedules of the same instance on $n$ processors differ by less than a factor 2. Adding processors does not guarantee a shorter schedule: there are instances with $n' > n$, the same order, times and list, and $\omega'/\omega$ arbitrarily close to $1 + (n-1)/n'$; doubling the processors ($n' = 2n$) can thus lengthen a list schedule by a factor approaching $(3n-1)/(2n)$, but never more. If $n \le n'$ and the order and times are unchanged, then for every list $L$ some list $L'$ satisfies $\omega' \le \omega$.

*Boundaries.* The rule is greedy and nonpreemptive with fixed priority lists; dynamically recomputed priorities (such as critical-path-first) and preemption are outside the statement. The bound compares two list schedules, not a list schedule with an arbitrary optimum, although with $n' = n$ and an optimal list it gives the $2 - 1/n$ approximation guarantee. How often near-worst cases arise in practice is an empirical question; the source reports only simulation evidence that ratios near 1.1 are common.

## Depends on

None.

## Proof depends on

None.

## Expansion

(1) In the second run, call the intervals in which a processor is idle *empty tasks*. Graham shows, by the backward construction of his two-processor proposition, that there is a chain $T_{j_1} \prec' T_{j_2} \prec' \dots \prec' T_{j_s}$ such that whenever some processor is idle, some other processor is executing one of the $T_{j_k}$. The construction starts from a task finishing at $\omega'$ and repeatedly steps back to an earlier task: a processor idle while a task has not yet started can only be idle because that task still waits for an unfinished $\prec'$-predecessor, since otherwise the scanning rule would have started it. (2) Hence the total idle time satisfies $\sum \mu'(\text{empty}) \le (n' - 1)\sum_{k} \mu'(T_{j_k})$, since at every idle moment at most $n' - 1$ processors are idle. (3) All $n'$ processors are busy or idle throughout $[0, \omega']$, so $n'\omega' = \sum_{T} \mu'(T) + \sum \mu'(\text{empty}) \le \sum_T \mu'(T) + (n'-1)\sum_k \mu'(T_{j_k})$. (4) $\sum_T \mu'(T) \le \sum_T \mu(T) \le n\omega$, because the first run processes all the work on $n$ processors within $[0, \omega]$. (5) The chain is also a chain for $\prec$ (as $\prec' \subseteq \prec$), so in the first run its tasks run one after another: $\sum_k \mu'(T_{j_k}) \le \sum_k \mu(T_{j_k}) \le \omega$. (6) Combining, $n'\omega' \le n\omega + (n'-1)\omega$, that is $\omega'/\omega \le 1 + (n-1)/n'$.

## Sources

- R. L. Graham, "Bounds for certain multiprocessing anomalies", *Bell System Technical Journal* 45(9) (November 1966), 1563–1581, doi:[10.1002/j.1538-7305.1966.tb01709.x](https://doi.org/10.1002/j.1538-7305.1966.tb01709.x), Section 1.1 (description of the system and the list-scheduling rule, pp. 1563–1564), Section I list of the four changes (p. 1567), Section II main Theorem and proof (pp. 1570–1571), Examples 5–8 showing the bound is attained to within $\varepsilon$ (pp. 1571–1580), the remark after Example 8 on $n \le n'$ (p. 1580), and Section III concluding remarks (pp. 1580–1581).
