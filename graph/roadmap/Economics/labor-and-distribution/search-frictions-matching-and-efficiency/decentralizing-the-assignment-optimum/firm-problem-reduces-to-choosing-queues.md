# A firm's problem reduces to choosing queues

In a [competitive search equilibrium of the assignment economy](competitive-search-equilibrium-of-the-assignment-economy.md), fix a firm type $n$ and expected incomes $v \in \mathbb R^M$, and for $q \in [0, \infty)^M$ put

$$R_n(q) = \sum_{m=1}^{M} e^{-Q_{m+1}} \bigl(1 - e^{-q_m}\bigr) x_{m,n}, \qquad F_n(q) = R_n(q) - \sum_{m=1}^{M} q_m v_m.$$

Then:

1. if $(w, q)$ satisfies the queue rule given $v$, then $\Pi_n(w, q) = F_n(q)$;
2. for every $q \in [0, \infty)^M$ there is a wage schedule $w$ such that $(w, q)$ satisfies the queue rule given $v$;
3. hence a pair $(w, q)$ satisfying the queue rule maximizes $\Pi_n$ among such pairs if and only if $q$ maximizes $F_n$ on $[0, \infty)^M$.

Now assume that $x_{m,n}$ is strictly increasing in the worker's type $m \in \{0, 1, \dots, M\}$ for every firm type $n$, that is $0 = x_{0,n} < x_{1,n} < \cdots < x_{M,n}$. Then $F_n$ has at most one maximizer on $[0, \infty)^M$, and $q$ maximizes $F_n$ there if and only if, for every $m$,

$$v_m \ge e^{-Q_m} x_{m,n} - \sum_{m'=1}^{m-1} e^{-Q_{m'+1}} \bigl(1 - e^{-q_{m'}}\bigr) x_{m',n},$$

with equality whenever $q_m > 0$.

## Depends on

- [Competitive search equilibrium of the assignment economy](competitive-search-equilibrium-of-the-assignment-economy.md)

## Proof depends on

- [Aggregate output as a weighted sum of exponentials of the queues](../assignment-with-coordination-frictions/output-as-a-weighted-sum-of-exponentials.md): $R_n$ is the type-$n$ summand of aggregate output divided by $\nu_n$, so it is differentiable and $\partial R_n / \partial q_m$ is the right-hand side above, the marginal product of a type-$m$ application. *Parts 1 and 2* are direct: for $q_m > 0$ the queue rule gives $e^{-Q_{m+1}}(1 - e^{-q_m}) w_m = q_m v_m$, and for $q_m = 0$ the factor $1 - e^{-q_m}$ vanishes; conversely take $w_m = q_m v_m e^{Q_{m+1}} / (1 - e^{-q_m})$ when $q_m > 0$ and $w_m = \min\{0, v_m e^{Q_{m+1}}\}$ when $q_m = 0$.
- [Aggregate output is strictly concave in the queues](../assignment-with-coordination-frictions/output-is-strictly-concave-in-the-queues.md): aggregate output is $\sum_n \nu_n R_n$ applied to the columns of the queue array, so varying one column only shows that $R_n$, hence $F_n$, is strictly concave. Two distinct maximizers would make their midpoint, which lies in the convex set $[0, \infty)^M$, strictly better.
- [Convex KKT conditions are sufficient](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/is-min-on-of-karush-kuhn-tucker-convex.md): with the convex function $-F_n$ and the constraints $-q_m \le 0$, multipliers $v_m - \partial R_n/\partial q_m(q) \ge 0$, complementary slackness from the equality when $q_m > 0$, and stationarity by construction, so the conditions make $q$ a maximizer. *Necessity:* if $q$ maximizes $F_n$ and $\partial F_n/\partial q_m(q) > 0$, then $F_n(q + t e_m) > F_n(q)$ for small $t > 0$; if $q_m > 0$ and the derivative is negative, the same holds for small $t < 0$. Hence the derivative is at most $0$, and $0$ when $q_m > 0$.

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551> (version read: the typeset journal article on the author's site, <https://home.uchicago.edu/~shimer/wp/published/assignment.pdf>): Section IV.B, the substitution of (8) into (9) giving (11) with the revenue function (12), and the text's observation that the first-order conditions coincide with the planner's condition (6).
