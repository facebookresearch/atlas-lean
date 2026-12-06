# Seat-line characterization of the outputs of a stationary divisor method

Let $(p, H)$ be an apportionment instance with $n$ states, let $\delta \in [0, 1]$, and assume $\delta > 0$ or $H \ge n$ (the house size assumption). For $x \in \{0, 1, \dots\}^n$ with $x_1 + \dots + x_n = H$, the following are equivalent:

1. $x \in f(p, H; \delta)$;
2. for every state $i$, $\ell_{i,x_i - 1}(\delta) \le \lambda_H(\delta)$ if $x_i \ge 1$, and $\ell_{i,x_i}(\delta) \ge \lambda_H(\delta)$ if $x_i \le H - 1$.

## Remarks

The assumption delimits the domain: for $\delta = 0$ and $H < n$, $f(p, H; 0)$ is empty, while every $x \in \{0, 1\}^n$ with $H$ entries equal to $1$ satisfies condition 2.

## Proof sketch

For $r \ge 0$ and an integer $x_i \ge 0$, $x_i \in [\![r]\!]_\delta$ holds exactly when $x_i - 1 + \delta \le r \le x_i + \delta$; with $r = \lambda p_i$ this reads $\ell_{i,x_i - 1}(\delta) \le \lambda \le \ell_{i,x_i}(\delta)$, where the left inequality is automatic when $x_i = 0$.

If $x \in f(p, H; \delta)$ with multiplier $\lambda > 0$, the $H$ seat lines $\ell_{i,t}$ with $t \le x_i - 1$ are at most $\lambda$ at $\delta$, so $\lambda_H(\delta) \le \lambda \le \ell_{i,x_i}(\delta)$ for every $i$ with $x_i \le H - 1$. If $\lambda_H(\delta) < \ell_{i,x_i - 1}(\delta)$ for some $i$, every seat line with value at most $\lambda_H(\delta)$ has $t \le x_j - 1$ (its value is below $\ell_{j,x_j}(\delta) \ge \lambda \ge \ell_{i,x_i - 1}(\delta)$) and $t \le x_i - 2$ for state $i$, so there are at most $H - 1$ of them, a contradiction.

Conversely, if $\delta > 0$ or $H > n$, then $\lambda_H(\delta) > 0$: all seat values are positive when $\delta > 0$, and only the $n$ lines with $t = 0$ vanish at $\delta = 0$. Condition 2 then makes $\lambda = \lambda_H(\delta)$ a multiplier for $x$; for a state with $x_i = H$ the upper inequality holds because the $H$ seat lines of state $i$ are at most $(H - 1 + \delta)/p_i$, so $\lambda_H(\delta) \le (H - 1 + \delta)/p_i$. If $\delta = 0$ and $H = n$, then $\lambda_H(0) = 0$, condition 2 forces $x = (1, \dots, 1)$, and every multiplier $\lambda$ with $0 < \lambda \le \min_i 1/p_i$ realizes it. When $\delta = 0$ and $H < n$, a positive multiplier gives every state at least one seat, which $H < n$ seats cannot do.

## Depends on

- [Seat lines and the threshold of an apportionment instance](seat-lines-and-the-threshold-of-an-apportionment-instance.md)

## Proof depends on

None beyond the statement prerequisites; the argument above follows the derivation of Observation 2 in the source (Section 3.2, p. 7). The source states Observation 2 for every $\delta \in [0, 1]$; the remark's domain is this page's own, since at $\delta = 0$ with $H < n$ the observation fails, as the remark shows.

## Sources

- J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, "New Combinatorial Insights for Monotone Apportionment", *Mathematics of Operations Research*, published online 14 October 2025 (Articles in Advance), <https://doi.org/10.1287/moor.2024.0817>; published version, on J. Correa's page: <http://dii.uchile.cl/~jcorrea/papers/Journals/2025CCSTV.pdf>. Section 3.2: the derivation before Observation 2 and Observation 2 itself.
