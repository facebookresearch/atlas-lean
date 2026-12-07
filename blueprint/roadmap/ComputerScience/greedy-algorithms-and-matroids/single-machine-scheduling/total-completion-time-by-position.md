# Total completion time as a position-weighted sum

Let $(j_1,\ldots,j_n)$ be a single-machine schedule of all $n$ jobs, each with processing time $p_j\ge 0$. All jobs are available at time $0$, and the machine runs the jobs in that order from time $0$, without idle time or preemption. Write $C_j$ for the completion time of job $j$. Then

$$
\sum_j C_j=\sum_{k=1}^n (n-k+1)p_{j_k}.
$$

The objective on the left is total weighted completion time with every job weight equal to $1$. The coefficient on the right depends on the position of a job, not on its identity.

## Expansion

Statement prerequisites:

- [Single-machine schedule](is-schedule.md)
- [Completion time on a single machine](completion-time.md)
- [Total weighted completion time](total-weighted-completion-time.md)

## Proof sketch

The processing time $p_{j_k}$ occurs in the prefix sums for positions $k,k+1,\ldots,n$, and in no earlier prefix. Summing all the completion times therefore counts it exactly $n-k+1$ times.

## Sources

- N. Shakhlevich, *Scheduling: Models and Algorithms*, School of Computing, University of Leeds, 2004/2005, Handout 2, "Single machine problems", Section 1, pp. 1–2, <https://web-static.stern.nyu.edu/om/faculty/pinedo/scheduling/shakhlevich/handout02.pdf>.
