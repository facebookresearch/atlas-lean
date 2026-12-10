# Stationary divisor methods and breaking points

An *apportionment instance* is a pair $(p, H)$ of a population vector $p \in \mathbb{N}^n$ (all $p_i \ge 1$) and a house size $H \in \mathbb{N}$, $H \ge 1$. For $\delta \in [0, 1]$ the $\delta$-*rounding* of $r \ge 0$ is $[\![r]\!]_\delta = \{0\}$ if $r < \delta$, $\{t\}$ if $t - 1 + \delta < r < t + \delta$ for some integer $t \ge 1$, and $\{t, t + 1\}$ if $r = t + \delta$ for some integer $t \ge 0$. The $\delta$-*divisor method* returns

$$f(p, H; \delta) = \Bigl\{x \in \{0, 1, \dots\}^n : \textstyle\sum_i x_i = H \text{ and there is } \lambda > 0 \text{ with } x_i \in [\![\lambda p_i]\!]_\delta \text{ for all } i\Bigr\}.$$

Jefferson's (D'Hondt's) method is $\delta = 1$, Webster's (Sainte-Laguë's) $\delta = 1/2$ and Adams's $\delta = 0$. The *breaking points* of $(p, H)$ are $\tau_0 = 0$ and, inductively, $\tau_i = \max\{\delta \in (\tau_{i-1}, 1] : f(p, H; \delta_1) = f(p, H; \delta_2) \text{ for all } \delta_1, \delta_2 \in (\tau_{i-1}, \delta)\}$, until $\tau_i = 1$.

## Remarks

Each $\delta$-divisor method is a divisor method in the sense of [Signpost sequences, rounding rules and the divisor apportionment set](../divisor-methods-as-optimization/signpost-rounding-and-apportionment-set.md), with the signpost sequence $s(t) = t - 1 + \delta$ and weights $p$: that sequence has $s(t) \in [t - 1, t]$, and $s(t) = t$ holds only for $\delta = 1$ while $s(t) = t - 1$ holds only for $\delta = 0$; and for $r > 0$ both rounding rules contain an integer $t \ge 0$ exactly when $t - 1 + \delta \le r \le t + \delta$ (for $t = 0$, exactly when $r \le \delta$). Since every $p_i \ge 1$ and $\lambda > 0$, each $\lambda p_i$ is positive, so under the house size assumption ($H \ge n$ when $\delta = 0$) $f(p, H; \delta)$ is the apportionment set $A_p(H)$ of that signpost sequence; for $\delta = 0$ and $H < n$, $f(p, H; 0)$ is empty, because the $0$-rounding of a positive number contains no $0$, so every $x_i \ge 1$.

## Depends on

- [Signpost sequences, rounding rules and the divisor apportionment set](../divisor-methods-as-optimization/signpost-rounding-and-apportionment-set.md)

## Proof depends on

None; this page states definitions, which have no proof. The remark is derived from the two definitions.

## Sources

- J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, "New Combinatorial Insights for Monotone Apportionment", *Mathematics of Operations Research*, published online 14 October 2025 (Articles in Advance), <https://doi.org/10.1287/moor.2024.0817>; published version, on J. Correa's page: <http://dii.uchile.cl/~jcorrea/papers/Journals/2025CCSTV.pdf>. Section 2 (instances) and Section 3 (the $\delta$-rounding rule, $\delta$-divisor methods, Definition 1 of breaking points).
