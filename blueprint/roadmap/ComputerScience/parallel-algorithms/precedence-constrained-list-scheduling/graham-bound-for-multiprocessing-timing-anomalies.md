# Graham's bound for multiprocessing timing anomalies

Changing the priority list, shortening task times, relaxing precedence constraints or changing the number of machines can lengthen a list schedule, but never by more than the factor $1 + (n-1)/n'$.

**Graham's list-scheduling system.** There are $n \ge 1$ identical processors, a finite set $T$ of tasks, a partial order $\prec$ on $T$ (if $T_i \prec T_j$, then $T_j$ cannot start before $T_i$ finishes) and processing times $\mu : T \to [0, \infty)$, real numbers that may be zero. Once started, a task runs without interruption until it completes. A *task list* $L$ is a linear ordering of $T$. Whenever a processor becomes free, at time $0$ or when some task completes, it scans $L$ from the beginning and starts the first task that has not begun and whose predecessors have all finished; if there is none it idles until some processor completes a task; when two processors try to start the same task at the same time, the lower-indexed one gets it. The *finishing time* $\omega$ is the least time by which all tasks are complete.

This is the real-time version of [greedy scheduling with precedence constraints](greedy-precedence-schedules.md). The [work-and-span bound for integer processing times](graham-precedence-bound.md) gives the corresponding estimate for unit time slots. Here processing times are real and may be zero, so the proof below accounts for durations of idle intervals instead of counting slots. It compares two runs with fixed priority lists.

**Theorem (Graham).** Run the tasks once with order $\prec$, times $\mu$, list $L$ and $n$ processors, with finishing time $\omega > 0$, and once with order $\prec'$, times $\mu'$, list $L'$ and $n'$ processors, with finishing time $\omega'$, where $\mu'(T) \le \mu(T)$ for every task and $\prec' \subseteq \prec$ (every constraint of the second run is also one of the first). Then

$$\frac{\omega'}{\omega} \le 1 + \frac{n - 1}{n'} .$$

The bound is best possible as a function of $n$ and $n'$: for each of the four changes alone (list, times, order, number of processors) there are instances whose ratio is arbitrarily close to it.

*Special cases.* With $n' = n$ the bound is $2 - 1/n$: any two list schedules of the same instance on $n$ processors differ by less than a factor 2. Adding processors does not guarantee a shorter schedule: for $n < n'$ there are instances with the same order, times and list whose ratio $\omega'/\omega = (n' + n - 1 + \varepsilon)/(n' + 2\varepsilon)$ is arbitrarily close to $1 + (n-1)/n'$; with $n' = 2n$ this approaches $(3n-1)/(2n)$. On the other hand, if $n \le n'$ and the order and times are unchanged, then for every list $L$ some list $L'$ gives $\omega' \le \omega$.

*Boundaries.* The rule is nonpreemptive with fixed priority lists; dynamically recomputed priorities (such as always starting the ready task that heads the longest chain of unexecuted tasks) and preemption are outside the statement. The bound compares two list schedules, not a list schedule with an arbitrary optimum. How often bad cases arise in practice is an empirical question: Graham notes that computer simulations indicate that examples in which $\omega'/\omega_0 \ge 1.1$, with $\omega_0$ the least finishing time over all lists, are quite common.

## Depends on

None.

## Proof depends on

None.

## Expansion

Premises, each taken from the source's proof (pp. 1567–1571).

1. *Chain lemma.* In the second run there is a chain $T_{j_1} \prec' T_{j_2} \prec' \dots \prec' T_{j_s}$ such that whenever a processor is idle, some other processor is executing one of the $T_{j_k}$. Graham proves this for two processors in the proof of his Proposition (p. 1568) and states that a slight modification of that argument gives it in general (p. 1570). The construction starts from a task with the latest finishing time and walks backwards: it takes the idle period finishing latest but not after the start of the current chain task, and a task finishing at that same moment and started no later than that idle period; that task must precede the current chain task in $\prec'$, since otherwise the scanning rule would have started the current task on the idle processor.
2. *Idle time.* Write $\sum \mu'(\varphi)$ for the total idle time of the second run, summed over the $n'$ processors. At each idle moment at least one processor runs a chain task, so at most $n' - 1$ are idle, and $\sum \mu'(\varphi) \le (n' - 1)\sum_{k} \mu'(T_{j_k})$ (the source's inequality (7)).
3. *Accounting.* Every processor is busy or idle throughout $[0, \omega']$, so $n'\omega' = \sum_{T} \mu'(T) + \sum \mu'(\varphi)$.
4. *Work bound.* $\sum_T \mu'(T) \le \sum_T \mu(T) \le n\omega$, because $\mu' \le \mu$ and the first run completes all the work on $n$ processors by time $\omega$.
5. *Chain bound.* Because $\prec' \subseteq \prec$, the chain of premise 1 is also a chain for $\prec$, so in the first run its tasks are executed one after another: $\sum_k \mu'(T_{j_k}) \le \sum_k \mu(T_{j_k}) \le \omega$.

Argument: by premises 3, 2, 4 and 5, $n'\omega' \le n\omega + (n' - 1)\omega$, that is $\omega'/\omega \le 1 + (n - 1)/n'$. Nothing in it needs integer times; zero times only shorten work and chains.

## Sources

- R. L. Graham, “Bounds on Multiprocessing Timing Anomalies”, *SIAM Journal on Applied Mathematics* 17(2), 1969, [paper hosted by IRISA](https://people.irisa.fr/Sophie.Pinchinat/AA/Graham1969SIAM.pdf). Theorem 1 (p. 419) compares the two systems with different processor counts, priority lists, task lengths and precedence constraints. Its proof ends with inequality (6) on p. 420. The following paragraph states that the bound is best possible, refers to the examples in the 1966 paper, and gives the equal-processor case for changing the list, task lengths or precedence alone.

- R. L. Graham, "Bounds for certain multiprocessing anomalies", *Bell System Technical Journal* 45(9) (November 1966), 1563–1581, doi:[10.1002/j.1538-7305.1966.tb01709.x](https://doi.org/10.1002/j.1538-7305.1966.tb01709.x); open scan in the Internet Archive's Bell System Technical Journal collection: <https://archive.org/details/bstj45-9-1563>. Section 1.1 (the system and the list-scheduling rule, pp. 1563–1564), the list of the four changes (p. 1567), the Proposition and its proof with the chain construction (pp. 1567–1569), the Theorem and its proof, inequalities (7)–(10) (pp. 1570–1571), Examples 5–8 showing the bound is attained to within $\varepsilon$, including Example 8 Case 1 with $n < n'$ (pp. 1571–1580), the remark after Example 8 on $n \le n'$ (p. 1580), and Section III, concluding remarks, including the simulation remark (pp. 1580–1581).
