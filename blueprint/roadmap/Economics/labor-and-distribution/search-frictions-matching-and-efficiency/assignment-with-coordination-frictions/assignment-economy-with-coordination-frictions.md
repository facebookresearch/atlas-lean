
# Assignment economy with coordination frictions

There are $M \ge 1$ types of workers and $N \ge 1$ types of firms (jobs); type-$m$ workers have measure $\mu_m > 0$ and type-$n$ firms have measure $\nu_n > 0$. A type-$m$ worker and a type-$n$ firm produce $x_{m,n} \ge 0$ when matched, and an unmatched agent produces nothing; set $x_{0,n} = 0$. The production function is increasing in each argument.

The planner may only tell all type-$m$ workers to apply to a type-$n$ firm with probability $p_{m,n}$, each worker applying to one firm, and each type-$n$ firm then hires its most productive applicant. The *queue* $q_{m,n} = \mu_m p_{m,n}/\nu_n \ge 0$ is the expected number of type-$m$ applications at a type-$n$ firm; the realized number is Poisson with mean $q_{m,n}$, independently across worker types. Write $Q_{m,n} = \sum_{m'=m}^{M} q_{m',n}$ for the queue of applicants at least as productive as type $m$, with $Q_{M+1,n} = 0$. A type-$n$ firm hires a type-$m$ worker with probability $e^{-Q_{m+1,n}}(1 - e^{-q_{m,n}})$, and *aggregate output* is

$$Y(q) = \sum_{n=1}^{N} \nu_n \sum_{m=1}^{M} e^{-Q_{m+1,n}} \bigl(1 - e^{-q_{m,n}}\bigr)\, x_{m,n},$$

a formula that defines $Y$ for every real array $q = (q_{m,n}) \in \mathbb R^{M \times N}$.

- *Feasibility.* An array $q$ is *feasible* if $q_{m,n} \ge 0$ for all $m, n$ and $\sum_{n=1}^{N} \nu_n\, q_{m,n} = \mu_m$ for every $m$.
- *Social optimum.* A *social optimum* is a feasible $q$ with $Y(q) \ge Y(q')$ for every feasible $q'$.

An array $q$ and shadow values $v = (v_1, \dots, v_M) \in \mathbb R^M$ satisfy the *complementary slackness conditions* if, for all $m$ and $n$,

$$v_m \ge e^{-Q_{m,n}}\, x_{m,n} - \sum_{m'=1}^{m-1} e^{-Q_{m'+1,n}} \bigl(1 - e^{-q_{m',n}}\bigr)\, x_{m',n},$$

with equality whenever $q_{m,n} > 0$. The right-hand side is the marginal product of a type-$m$ application at a type-$n$ firm.

## Depends on

None: the definition is stated directly in terms of real numbers, finite sums and the exponential function; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551> (version read: the typeset journal article on the author's site, <https://home.uchicago.edu/~shimer/wp/published/assignment.pdf>): Section II (participants and production) and Section III (job applications (1), queues (2), output (3), the resource constraint (4) and the first-order condition (6)). The source writes $m_m$ and $n_n$ for the measures; this page writes $\mu_m$ and $\nu_n$.
