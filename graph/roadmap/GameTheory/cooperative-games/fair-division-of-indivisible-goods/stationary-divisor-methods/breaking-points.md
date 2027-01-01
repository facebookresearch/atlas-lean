# Breaking points

Let $(p, H)$ be an apportionment instance, with a population $p_i \ge 1$
for each state $i$ of a finite set of states and a house size $H \ge 1$. For a real number
$\delta$, let $f(p, H; \delta)$ be the output of the $\delta$-divisor method: the set of seat
vectors $x \in \{0, 1, \dots\}^n$, $n$ being the number of states, with $\sum_i x_i = H$ for which
there is $\lambda > 0$ with $x_i \in [\![\lambda p_i]\!]_\delta$ for every $i$, where
$[\![r]\!]_\delta$ is the set of natural numbers that is $\{0\}$ if $r < \delta$, $\{t\}$ if
$t - 1 + \delta < r < t + \delta$ for some integer $t \ge 1$, and $\{t, t + 1\}$ if
$r = t + \delta$ for some integer $t \ge 0$, the union of these sets over the cases that hold. The
breaking points of $(p, H)$ are $\tau_0 = 0$ and, inductively,

$$
\tau_i = \max \bigl\{\delta \in (\tau_{i-1}, 1] : f(p, H; \delta_1) = f(p, H; \delta_2) \text{ for
  all } \delta_1, \delta_2 \in (\tau_{i-1}, \delta)\bigr\},
$$

until $\tau_i = 1$: the terms $\tau_0, \dots, \tau_r$ of a finite sequence with $\tau_0 = 0$ and
$\tau_r = 1$ such that, for $1 \le i \le r$, $\tau_{i-1} < 1$ and $\tau_i$ is the greatest element
of that set. If no such sequence exists, there are no breaking points.

## Sources

- introduced here, for the breaking points of J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, *New Combinatorial Insights for Monotone Apportionment*, Mathematics of Operations Research, Articles in Advance (2025), 1–35 (the version read: the published version, posted on J. Correa's page), Section 3.1, Definition 1, p. 5, where the recursion is stated for instances with $n \ge 1$ states, with the maxima taken to exist and the recursion taken to reach $1$ after finitely many steps.
