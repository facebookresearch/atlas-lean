# Adjacent interchange for total completion time

Consider a single-machine schedule of jobs with real processing times $p_j\ge 0$, all available at time $0$. The machine runs the jobs from time $0$, without idle time or preemption. Let $\sigma'$ be obtained from $\sigma$ by exchanging two adjacent jobs $a,b$ with $a$ before $b$ in $\sigma$. If $F(\sigma)=\sum_j C_j(\sigma)$ is the total completion time, then

$$
F(\sigma')-F(\sigma)=p_b-p_a.
$$

The interchange strictly decreases the objective if $p_a>p_b$ and leaves it unchanged if $p_a=p_b$.

## Depends on

- [Single-machine schedule](is-schedule.md)
- [Completion time on a single machine](completion-time.md)
- [Total weighted completion time](total-weighted-completion-time.md)

## Proof depends on

- [Total completion time as a position-weighted sum](total-completion-time-by-position.md)

## Proof sketch

In the position-weighted sum only positions $k,k+1$ change, with adjacent coefficients $n-k+1,n-k$. The new value minus the old value is $(n-k+1)(p_b-p_a)+(n-k)(p_a-p_b)=p_b-p_a$.

## Sources

- N. Shakhlevich, *Scheduling: Models and Algorithms*, School of Computing, University of Leeds, 2004/2005, Handout 2, "Single machine problems", Section 1, p. 2 and the adjacent pairwise interchange formula in Theorem 1, p. 3 (take both weights equal to $1$), <https://web-static.stern.nyu.edu/om/faculty/pinedo/scheduling/shakhlevich/handout02.pdf>.
