# Stationary divisor methods are divisor methods

Let $(p, H)$ be an apportionment instance,
with a population $p_i \ge 1$ for each state $i$ of a finite set of $n$ states and a house size
$H \ge 1$, and let $\delta \in [0, 1]$. For a real number $r$, write $[\![r]\!]_\delta$ for the set
of natural numbers that is $\{0\}$ if $r < \delta$, $\{t\}$ if $t - 1 + \delta < r < t + \delta$ for
some integer $t \ge 1$, and $\{t, t + 1\}$ if $r = t + \delta$ for some integer $t \ge 0$, the union
of these sets over the cases that hold, and let
$f(p, H; \delta) = \{x \in \{0, 1, \dots\}^n : \sum_i x_i = H \text{ and there is } \lambda > 0
\text{ with } x_i \in [\![\lambda p_i]\!]_\delta \text{ for all } i\}$ be the output of the
$\delta$-divisor method. Let $s$ be the sequence with $s(0) = 0$ and $s(t) = t - 1 + \delta$ for
$t \ge 1$. For a real number $r > 0$, let $[r]_s$ be the set of natural numbers $t$ with
$s(t) \le r \le s(t + 1)$, and let $A_p(H)$ be the set of seat vectors $x$ with $\sum_i x_i = H$ for
which some $\lambda > 0$ has $x_i \in [\lambda p_i]_s$ for every $i$. Then:

1. $s$ is a signpost sequence: $s(0) = 0$, $t - 1 \le s(t) \le t$ for every $t \ge 1$, and there
   are no $t \ge 1$ and $u \ge 2$ with $s(t) = t$ and $s(u) = u - 1$;
2. for every $t \ge 1$, $s(t) = t$ exactly when $\delta = 1$, and $s(t) = t - 1$ exactly when
   $\delta = 0$;
3. for every $r > 0$ and every natural number $t$, $t \in [\![r]\!]_\delta$ exactly when
   $t - 1 + \delta \le r \le t + \delta$, and $t \in [r]_s$ exactly when
   $t - 1 + \delta \le r \le t + \delta$; and $0 \in [\![r]\!]_\delta$ and $0 \in [r]_s$ each hold
   exactly when $r \le \delta$;
4. $f(p, H; \delta) = A_p(H)$;
5. if $\delta = 0$ and $H < n$, then $f(p, H; 0)$ is empty.

## Sources

- derived here, from the $\delta$-divisor methods of J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, *New Combinatorial Insights for Monotone Apportionment*, Mathematics of Operations Research, Articles in Advance (2025), 1–35 (the version read: the published version, posted on J. Correa's page), Section 3, p. 5, which calls them a subclass of the divisor methods.
