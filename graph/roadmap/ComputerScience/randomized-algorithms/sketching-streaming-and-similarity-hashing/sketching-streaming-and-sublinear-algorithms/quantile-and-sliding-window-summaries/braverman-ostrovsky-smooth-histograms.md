# Braverman–Ostrovsky: smooth histograms for sliding windows

Braverman and Ostrovsky introduced smooth histograms, which convert any insertion-only streaming approximation of a smooth function into a sliding-window algorithm with only logarithmic overhead, covering all frequency moments and many other statistics.

**Theorem (Braverman–Ostrovsky, 2007).** Fix constants $0 < \beta \le \alpha < 1$. A function $f$ from finite streams to $\mathbb{R}_{\ge 0}$ is *$(\alpha, \beta)$-smooth* if (a) $f(B) \ge f(C)$ whenever $C$ is a suffix of $B$, and (b) whenever $C$ is a suffix of $B$ with $(1 - \beta) f(B) \le f(C)$, then $(1 - \alpha) f(BD) \le f(CD)$ for every continuation $D$. Suppose an insertion-only streaming algorithm $\Lambda$, given $\varepsilon \le \beta/8$ and $\delta' \in (0, 1)$, maintains on every stream, at every fixed time, an estimate within a factor $1 \pm \varepsilon$ of $f$ of the stream read so far, with probability at least $1 - \delta'$, using $g(\varepsilon, \delta')$ bits. Fix a window size $N \ge 2$ and a bound $L \ge N$ on the stream length, and assume there is a constant $c \ge 1$ such that every positive value of $f$ on streams of length at most $N$ lies in $[1, N^{c}]$. Then for every $\delta \in (0, 1)$ there is a sliding-window algorithm that, on every stream of length at most $L$, with probability at least $1 - \delta$ simultaneously at every time, outputs an estimate $\hat f$ of $f(W)$, where $W$ is the window of the last $N$ items (or the whole stream if it is shorter), with

$$
(1 - \alpha)(1 - \varepsilon)\, f(W) \le \hat f \le (1 + \varepsilon)\, f(W).
$$

The algorithm keeps at most $K = 5 + \lceil 8 c \ln N / \beta \rceil$ instances of $\Lambda$ at every time, on every run (whether or not the estimates are accurate), each run with failure parameter $\delta' = \delta / L^{2}$, so it uses $O\bigl(\tfrac{1}{\beta} \log N \cdot (g(\varepsilon, \delta/L^2) + \log N)\bigr)$ bits unconditionally. For $N = 1$ the window is the last item, and restarting $\Lambda$ at every arrival gives the estimate within a factor $1 \pm \varepsilon$ with probability at least $1 - \delta'$ at each fixed time, using $g(\varepsilon, \delta') + O(1)$ bits.

## Expansion

The algorithm runs instances of $\Lambda$ started at times $x_1 < x_2 < \cdots < x_s$, starting a new instance at every arrival. Whenever $\mathrm{est}(x_{i+2}) \ge (1 - \beta/2)\,\mathrm{est}(x_i)$ it deletes the instance $x_{i+1}$; it deletes $x_1$ once $x_2$ is at or before the start of the window; and if more than $K$ instances remain (which happens only when some estimate is inaccurate) it deletes the oldest ones, so the cap holds on every run. Only $x_1$ can start before the window; for it the algorithm stores a flag recording that it does, not its age, and every other instance stores its start relative to the current time, below $N$, in $O(\log N)$ bits.

Correctness uses the events that the instance started at time $x$ is accurate at time $\tau$, for all $1 \le x \le \tau \le L$: a fixed family of at most $L^2$ events, independent of which instances the algorithm happens to keep, so with $\delta' = \delta/L^2$ all of them hold with probability at least $1 - \delta$. On that event a deletion of $x_{i+1}$ at time $\tau$ certifies $f(B_{x_{i+2}}) \ge (1 - \beta/2)\tfrac{1 - \varepsilon}{1 + \varepsilon} f(B_{x_i}) \ge (1 - \beta) f(B_{x_i})$ at time $\tau$, where $B_x$ is the stream from time $x$ on and $\varepsilon \le \beta/8$ is used. Conversely, among survivors $f(B_{x_{i+2}}) < (1 - \beta/2)\tfrac{1 + \varepsilon}{1 - \varepsilon} f(B_{x_i}) \le (1 - \beta/4) f(B_{x_i})$ whenever $f(B_{x_i}) \gt 0$, and if $\mathrm{est}(x_i) = 0$ then $x_{i+1}$ is deleted, so at most two survivors have value zero. The survivors after $x_1$ start inside the window, so their positive values lie in $[1, N^{c}]$ and drop by a factor $1 - \beta/4$ every two instances; hence at most $4 + 8 c \ln N/\beta$ of them survive and the cap $K$ is never reached on the good event. At query time, if a survivor starts exactly at the window start, its estimate is output. Otherwise the window start lies strictly between $x_1$ and $x_2$, and all instances that once lay between them have been deleted. The last of these deletions happened at a time $\tau \ge x_2$, since the instance started just before $x_2$ can be deleted only when a later one exists; it made $x_1$ and $x_2$ adjacent and so certified $(1 - \beta) f(B_{x_1}) \le f(B_{x_2})$ at time $\tau$. Earlier deletions between them, possibly before $x_2$ existed, certify nothing about this pair. Smoothness (b) propagates the certified inequality to $(1 - \alpha) f(B_{x_1}) \le f(B_{x_2})$ now. As $f(B_{x_2}) \le f(W) \le f(B_{x_1})$ by (a), outputting $\mathrm{est}(x_2)$ gives the stated bounds.

Key unstated prerequisites needed before this node is ready for formalization:

- Monotonicity and smoothness of the target function, and their verification for concrete statistics such as frequency moments.
- The deletion rule and the potential argument bounding the number of surviving instances, using the bounded range of positive values.
- The union bound over the fixed family of all start times and query times up to the length bound $L$, independent of the adaptive choice of surviving instances.

## Depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../frequency-moments-of-data-streams/streaming-algorithm.md)

## Proof depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../frequency-moments-of-data-streams/streaming-algorithm.md)

## Sources

- V. Braverman and R. Ostrovsky, “Smooth Histograms for Sliding Windows”, *48th Annual IEEE Symposium on Foundations of Computer Science (FOCS'07)* (2007), 283–293, [doi:10.1109/focs.2007.55](https://doi.org/10.1109/focs.2007.55) (the smooth-histogram construction and its main theorem; the explicit union bound over all start and query times and the instance cap are stated here to make the probabilistic argument non-adaptive).
