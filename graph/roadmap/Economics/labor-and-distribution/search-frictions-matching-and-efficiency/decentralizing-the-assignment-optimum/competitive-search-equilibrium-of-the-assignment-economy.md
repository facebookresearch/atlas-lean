# Competitive search equilibrium of the assignment economy

Consider the [wage-posting game with anonymity](wage-posting-game-with-anonymity.md) in the [assignment economy with coordination frictions](../assignment-with-coordination-frictions/assignment-economy-with-coordination-frictions.md), with firms hiring their most productive applicant. Let $v = (v_1, \dots, v_M) \in \mathbb R^M$ be workers' expected incomes, $v_m$ being what a type-$m$ worker expects at her best alternative job.

For a firm's wage schedule $w = (w_1, \dots, w_M) \in \mathbb R^M$ and queues $q = (q_1, \dots, q_M) \in [0, \infty)^M$, write $Q_m = \sum_{m'=m}^{M} q_{m'}$ and $Q_{M+1} = 0$. The pair $(w, q)$ satisfies the *queue rule* given $v$ if, for every $m$, either $q_m > 0$ and

$$v_m = e^{-Q_{m+1}}\,\frac{1 - e^{-q_m}}{q_m}\, w_m,$$

or $q_m = 0$ and $v_m \ge e^{-Q_{m+1}} w_m$. Here $e^{-Q_{m+1}}(1 - e^{-q_m})/q_m$ is the probability that a type-$m$ applicant is hired. A type-$n$ firm's expected profit from $(w, q)$ is

$$\Pi_n(w, q) = \sum_{m=1}^{M} e^{-Q_{m+1}} \bigl(1 - e^{-q_m}\bigr) \bigl(x_{m,n} - w_m\bigr).$$

A *competitive search equilibrium* consists of wages $w_{m,(n,j)} \in \mathbb R$ and queues $q_{m,(n,j)} \ge 0$ for every firm $(n, j)$ and worker type $m$, and expected incomes $v \in \mathbb R^M$, such that:

- *profit maximization:* for every firm $(n, j)$, its pair of wage and queue vectors satisfies the queue rule given $v$ and maximizes $\Pi_n$ over all pairs in $\mathbb R^M \times [0, \infty)^M$ that satisfy the queue rule given $v$;
- *resource constraint:* for every $m$ and $n$, the function $j \mapsto q_{m,(n,j)}$ is Lebesgue integrable on $[0, \nu_n]$, and $\mu_m = \sum_{n=1}^{N} \int_0^{\nu_n} q_{m,(n,j)}\, dj$ for every $m$.

## Depends on

- [Assignment economy with coordination frictions](../assignment-with-coordination-frictions/assignment-economy-with-coordination-frictions.md)
- [Wage-posting game with anonymity](wage-posting-game-with-anonymity.md)

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551> (version read: the typeset journal article on the author's site, <https://home.uchicago.edu/~shimer/wp/published/assignment.pdf>): Section IV.A, worker indifference (7), the queue equation (8) with the text's rule for solving it (look first for a positive solution, else use a zero queue), expected profit (9), the definition of a competitive search equilibrium and the resource constraint (10). The source writes the two cases of the queue rule as the single equation $q_m v_m = e^{-Q_{m+1}}(1 - e^{-q_m}) w_m$ together with that solution rule.
