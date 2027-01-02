# Datar–Gionis–Indyk–Motwani: counting over sliding windows with exponential histograms

Datar, Gionis, Indyk and Motwani showed that exponential histograms maintain a $(1 \pm \varepsilon)$-approximation of the number of ones among the last $N$ bits of a stream in $O(\frac{1}{\varepsilon}\log^2 N)$ bits, and that $\Omega(\frac{1}{\varepsilon}\log^2(\varepsilon N))$ bits are necessary for $2/N \le \varepsilon \le 1/2$.

**Theorem (Datar–Gionis–Indyk–Motwani, 2002).** Fix a window size $N \ge 1$ and $\varepsilon \in (0, 1)$. A stream of bits arrives one bit per time step, and $c_t$ denotes the number of ones among the last $\min(t, N)$ bits at time $t$. (a) There is a deterministic streaming algorithm that maintains at every time $t$ an estimate $\hat c_t$ with $|\hat c_t - c_t| \le \varepsilon\, c_t$ (so $\hat c_t = 0$ exactly when $c_t = 0$), using $O\bigl(\frac{1}{\varepsilon} \log^2 N\bigr)$ bits of memory for $N \ge 2$ (and $O(1)$ bits for $N = 1$), with $O(1)$ amortized and $O(\log N)$ worst-case time per bit. (b) For $0 \lt \varepsilon \le 1/2$ with $\varepsilon N \ge 2$, every deterministic streaming algorithm that maintains such estimates for all bit streams uses at least $\Omega\bigl(\frac{1}{\varepsilon} \log^2(\varepsilon N)\bigr)$ bits, with an absolute constant in $\Omega$. Some upper limit on $\varepsilon$ is necessary: for $\varepsilon = 1 - 1/N$, reporting $1$ when the window contains a one and $0$ otherwise is accurate, since $c - 1 \le (1 - 1/N) c$ for $1 \le c \le N$, and it needs only the age of the last one, capped at $N$, in $O(\log N)$ bits. (c) The method extends to the sum of the last $N$ values of a stream of integers in $\{0, \dots, R\}$, with relative error $\varepsilon$, in $O\bigl(\frac{1}{\varepsilon}\log N\,(\log N + \log R)\bigr)$ bits for $N \ge 2$ and $R \ge 2$; for $R = 0$ the sum is always $0$, for $R = 1$ this is part (a), and for $N = 1$ storing the last value takes $O(\log(R + 1))$ bits.

## Expansion

An exponential histogram partitions the ones currently in the window into buckets, each recorded by the timestamp of its most recent one and a size that is a power of two; with $k = \lceil 1/\varepsilon \rceil$, at most $\lceil k/2 \rceil + 1$ buckets of each size are kept, and when a size class overflows, its two oldest buckets are merged into one of twice the size. Merging maintains the invariant that every size smaller than the size of the oldest bucket has at least $\lceil k/2 \rceil$ buckets. At every tick, before the new bit is processed, the oldest bucket is discarded if its timestamp has age $N$, so every stored timestamp lies in the last $N$ time steps; this check is made on the tick at which the age reaches $N$, before the timestamp, stored modulo $N$ in $O(\log N)$ bits, could alias the timestamp of an unexpired bucket. Only the oldest bucket can contain ones that have left the window; since its most recent one is in the window, the number of its ones still in the window lies in the integer interval $[1, s]$, where $s$ is its size. The estimate is the total size of all buckets except the oldest, plus the midpoint $(s + 1)/2$ of that interval (which equals $s$ when $s = 1$). The error is then at most $(s - 1)/2$, while the invariant forces at least $\lceil k/2 \rceil (1 + 2 + \cdots + s/2) \ge (k/2)(s - 1)$ ones in the younger buckets, so the true count is at least $(k/2)(s - 1) + 1$ and the relative error is at most $1/k \le \varepsilon$; there are $O(\frac{1}{\varepsilon} \log N)$ buckets. Half the size, $s/2$, would not do: with $\varepsilon = 1/10$, $k = 10$, $N = 20$ and seven consecutive ones, the first overflow of the size-$1$ class leaves one bucket of size $2$ and five of size $1$, nothing has expired, the true count is $7$, and $5 + 2/2 = 6$ has relative error $1/7 \gt 1/10$, whereas the midpoint gives $6.5$. The lower bound encodes a family of $2^{\Omega(\frac{1}{\varepsilon} \log^2(\varepsilon N))}$ bit strings whose window counts must be distinguished at some later time.

Key unstated prerequisites needed before this node is ready for formalization:

- The exponential-histogram invariant (bounded number of buckets per size) and its maintenance by merging.
- The error analysis of the oldest bucket with the midpoint estimator $(s + 1)/2$ of the feasible survival interval $[1, s]$, and expiration on the tick at which the age reaches $N$ before modular timestamps can alias.
- The fooling-set argument for the deterministic space lower bound.

## Depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../frequency-moments-of-data-streams/streaming-algorithm.md)

## Proof depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../frequency-moments-of-data-streams/streaming-algorithm.md)

## Sources

- M. Datar, A. Gionis, P. Indyk and R. Motwani, “Maintaining Stream Statistics over Sliding Windows”, *SIAM Journal on Computing* 31(6) (2002), 1794–1813, [doi:10.1137/s0097539701398363](https://doi.org/10.1137/s0097539701398363) (main upper and lower bound theorems for basic counting and their extension to sums).
