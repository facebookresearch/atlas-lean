# Systems of runs

A distributed system consists of a finite set $\{p_1, \dots, p_n\}$ of $n \ge 2$ processors, connected by a communication network along whose links they send each other messages. Time is an external real time, which the processors in general cannot observe directly. The processors are state machines that may have clocks; a clock is a monotone nondecreasing function of real time.

A *run* $r$ describes an execution of the system from time $0$ on, the system being taken to execute forever. A *point* is a pair $(r, t)$ of a run $r$ and a time $t \ge 0$. In the run $r$, processor $p_i$ wakes up at a time $t_{\mathrm{init}}(p_i, r) \ge 0$, in its *initial state*. When the processors have clocks, $\tau(p_i, r, t)$ is the reading of $p_i$'s clock at the point $(r, t)$; it is undefined for $t < t_{\mathrm{init}}(p_i, r)$ and is a monotone nondecreasing function of $t$ for $t \ge t_{\mathrm{init}}(p_i, r)$.

The run associates with every point $(r, t)$ and every processor $p_i$ its *local history* $h(p_i, r, t)$. If $t < t_{\mathrm{init}}(p_i, r)$, the history is empty. If $t \ge t_{\mathrm{init}}(p_i, r)$, it consists of $p_i$'s initial state and the finite sequence of messages that $p_i$ has sent and received up to, but not including, those sent or received at time $t$, in the order in which they were sent or received. When $p_i$ has a clock, each of these messages is marked with the reading $\tau(p_i, r, t')$ of the clock at the time $t'$ at which it was sent or received, and the history also includes the range of values that the clock has read up to and including time $t$.

A *system* is identified with a set $R$ of runs, its possible runs, and $(r, t)$ is a *point of* $R$ when $r \in R$.

## Depends on

None.

## Sources

- J. Y. Halpern and Y. Moses, "Knowledge and common knowledge in a distributed environment", *Journal of the ACM* 37(3):549–587, 1990, doi:[10.1145/79147.79161](https://doi.org/10.1145/79147.79161); read as [arXiv:cs/0006009v1](https://arxiv.org/abs/cs/0006009v1), whose page numbers are used: Section 5, pp. 10–11 (processors and clocks, runs and points, wake-up times, initial states, the clock time function, local histories, and the identification of a system with its set of runs).
