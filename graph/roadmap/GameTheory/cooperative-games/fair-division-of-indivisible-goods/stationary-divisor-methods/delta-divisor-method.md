# δ-divisor method

Let $(p, H)$ be an apportionment instance, with a population $p_i \ge 1$
for each state $i$ of a finite set of states and a house size $H \ge 1$, and let $\delta$ be a real
number. For a real number $r$, write $[\![r]\!]_\delta$ for the set of natural numbers that is
$\{0\}$ if $r < \delta$, $\{t\}$ if $t - 1 + \delta < r < t + \delta$ for some integer $t \ge 1$,
and $\{t, t + 1\}$ if $r = t + \delta$ for some integer $t \ge 0$, the union of these sets over the
cases that hold. The output of the $\delta$-divisor method is the set

$$
f(p, H; \delta) = \Bigl\{x \in \{0, 1, \dots\}^n : \textstyle\sum_i x_i = H \text{ and there is }
  \lambda > 0 \text{ with } x_i \in [\![\lambda p_i]\!]_\delta \text{ for all } i\Bigr\}
$$

of seat vectors, $n$ being the number of states. Jefferson's method is $\delta = 1$, Webster's
$\delta = 1/2$ and Adams's $\delta = 0$.

## Sources

- introduced here, for the $\delta$-divisor methods of J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, *New Combinatorial Insights for Monotone Apportionment*, Mathematics of Operations Research, Articles in Advance (2025), 1–35 (the version read: the published version, posted on J. Correa's page), Section 3, p. 5, which is stated there for $\delta \in [0, 1]$.
